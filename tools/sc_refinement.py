#!/usr/bin/env python3
"""Fresh ordinary-path sequential-memory simulation checks (no speculation).

The view retains all directory/network steps and ordinary CPU steps verbatim,
and excludes the speculative delta. Historical models are never edited.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from handoff_contracts import HandoffSpec, a, o, neg, eq
from handoff_evidence import Evidence, find_trace, lift
from proof_run import tracked_report

ROOT = Path(__file__).resolve().parents[1]
CPU = re.compile(r"core(\d+):(issue_([123])|ask_(read|write)|complete_(read|store|cas))_line(\d+)$")


def check_kernel(output, lean=None):
    executable = lean or os.environ.get("LEAN_BIN") or shutil.which("lean")
    if not executable:
        raise RuntimeError("Lean is required: set LEAN_BIN or pass --lean")
    source = ROOT / "proofs/SequentialConsistency.lean"
    content = source.read_text()
    if re.search(r"\b(sorry|admit)\b|^\s*(axiom|constant)\s", content, re.M):
        raise RuntimeError("Unfinished proof or custom axiom")
    version = subprocess.run([executable, "--version"], check=True, capture_output=True, text=True, timeout=15).stdout.strip()
    done = subprocess.run([executable, str(source)], capture_output=True, text=True, timeout=90)
    Path(output, "lean.stdout").write_text(done.stdout + done.stderr)
    if done.returncode:
        raise RuntimeError("Lean SC proof failed: " + done.stdout + done.stderr)
    theorems = ("run_has_sequential_memory_history", "run_preserves_call_order", "finite_trace_refinement",
                "concrete_trace_has_sc_history", "wrong_read_is_not_sequential", "simulation_lifts_finite_run",
                "every_finite_execution_has_sc_history")
    dependencies = {}
    for name in theorems:
        match = re.search(r"'CacheSC\." + name + r"' depends on axioms: \[([^]]*)\]", done.stdout)
        no_axioms = f"'CacheSC.{name}' does not depend on any axioms" in done.stdout
        if not match and not no_axioms:
            raise RuntimeError(f"Missing checked dependency report: {name}")
        axioms = [x.strip() for x in match[1].split(",") if x.strip()] if match else []
        if not set(axioms) <= {"propext", "Quot.sound", "Classical.choice"}:
            raise RuntimeError("Unexpected SC theorem axiom")
        dependencies[name] = axioms
    return {"passed": True, "version": version, "source": str(source.relative_to(ROOT)),
            "sha256": hashlib.sha256(source.read_bytes()).hexdigest(), "theorems": dependencies,
            "trust_boundary": "General trace theorem checked in Lean; concrete SMT formulas and Z3 validity are not kernel replayed."}


class OrdinarySpec(HandoffSpec):
    def steps(self):
        all_steps = super().steps()
        excluded = {name for name, _ in self.delta_steps()}
        result = [(name, step) for name, step in all_steps if name not in excluded]
        for name, _ in result:
            if not (name.startswith("l") and "::" in name) and not CPU.fullmatch(name):
                raise ValueError(f"Unclassified ordinary step: {name}")
        if len(dict(result)) != len(result):
            raise ValueError("Duplicate step")
        return result


def memory(m, line, nxt=False):
    return f"(select {m.v(f'payload_{line}', nxt)} {m.pl(line, 'latest', nxt=nxt)})"


def simulation_goals(m):
    """Negated local simulation laws, including all cross-line frames.

    Reference state: mem[l] = payload[l][latest[l]], plus each CPU's pending
    command (busy/op/target/expected/newval). Calls capture arbitrary inputs;
    only completions may change memory or produce read/CAS results.
    """
    goals = {"initial": a(m.init(), neg(m.inv())),
             "induction": a(m.inv(), m.T(), neg(m.inv(True))),
             "initial_no_pending": a(m.init(), o(*(m.cpu(c, 'busy') for c in range(m.n))))}
    goals["pending_command_domain"] = a(m.inv(), o(*(a(m.cpu(c, "busy"),
        neg(a(o(*(eq(m.cpu(c, "op"), str(op)) for op in (1, 2, 3))),
              f"(<= 0 {m.cpu(c, 'target')})", f"(< {m.cpu(c, 'target')} {m.k})"))) for c in range(m.n))))
    for index, (name, step) in enumerate(m.steps()):
        match = CPU.fullmatch(name)
        actor = int(match[1]) if match else None
        line = int(match[6]) if match else None
        completion = match[5] if match else None
        issue = int(match[3]) if match and match[3] else None
        laws = []
        for l in range(m.k):
            before, after = memory(m, l), memory(m, l, True)
            desired = m.cpu(actor, "newval") if actor is not None else "0"
            expected = m.cpu(actor, "expected") if actor is not None else "0"
            updated = before
            if l == line and completion == "store":
                updated = desired
            elif l == line and completion == "cas":
                updated = f"(ite {eq(before, expected)} {desired} {before})"
            laws.append(eq(after, updated))
        for c in range(m.n):
            busy, busy_next = m.cpu(c, "busy"), m.cpu(c, "busy", True)
            if c == actor and issue:
                laws += [neg(busy), busy_next, eq(m.cpu(c, "op", True), str(issue)),
                         eq(m.cpu(c, "target", True), str(line))]
            elif c == actor and completion:
                laws += [busy, neg(busy_next), eq(m.cpu(c, "target"), str(line)),
                         eq(m.cpu(c, "op"), str({"read": 1, "store": 2, "cas": 3}[completion]))]
                if completion in ("read", "cas"):
                    laws.append(eq(m.cpu(c, "observed", True), memory(m, line)))
                if completion == "cas":
                    laws.append(eq(m.cpu(c, "cas_success", True), eq(memory(m, line), m.cpu(c, "expected"))))
            else:
                laws.append(eq(busy_next, busy))
                laws += [eq(m.cpu(c, field, True), m.cpu(c, field))
                         for field in ("op", "target", "expected", "newval")]
            if not (c == actor and completion in ("read", "cas")):
                laws += [eq(m.cpu(c, field, True), m.cpu(c, field))
                         for field in ("observed", "cas_success")]
        goals[f"step_{index}_simulation"] = a(m.inv(), step, neg(a(*laws)))
    return goals


def publication_checks(m, evidence, prefix):
    """Initialized 32-step two-line sanity trace; not the unbounded proof."""
    if m.n < 2 or m.k < 2:
        return []
    path = []
    for line in (0, 1):
        path += [f"core0:issue_2_line{line}", f"core0:ask_write_line{line}",
                 f"l{line}::dir:start_rqW_c0", f"l{line}::dir:grant_M_c0",
                 f"l{line}::net:deliver_grM_c0", f"l{line}::dir:accept_gack_c0", f"core0:complete_store_line{line}"]
    flag_end = None
    for line in (1, 0):
        recall = "to_O_from_2" if m.variant == "MOESI" else "to_I_from_2"
        accept = "O_read" if m.variant == "MOESI" else "drop"
        grant = "S" if m.variant == "MOESI" else "E"
        path += [f"core1:issue_1_line{line}", f"core1:ask_read_line{line}", f"l{line}::dir:start_rqR_c1",
                 f"l{line}::net:deliver_recall_{recall}{'' if m.variant == 'MOESI' else '_read'}_c0",
                 f"l{line}::dir:accept_wb_{accept}_c0", f"l{line}::dir:grant_{grant}_c1",
                 f"l{line}::net:deliver_grS_c1", f"l{line}::dir:accept_gack_c1", f"core1:complete_read_line{line}"]
        if line == 1:
            flag_end = len(path)
    declarations = "\n".join(f"(declare-const {key}_t{t} {typ})" for t in range(len(path)+1) for key, typ in m.types.items())
    steps = dict(m.steps())
    terms = [lift(m, m.init(), 0), lift(m, eq(memory(m, 0), "0"), 0), lift(m, eq(memory(m, 1), "0"), 0)]
    terms += [lift(m, steps[name], t) for t, name in enumerate(path)]
    terms += [lift(m, eq(m.cpu(0, "newval"), "42"), 1), lift(m, eq(m.cpu(0, "newval"), "1"), 8),
              lift(m, eq(m.cpu(1, "observed"), "1"), flag_end)]
    return [evidence.check(prefix + "/publication_" + label, declarations,
                           a(*terms, lift(m, eq(m.cpu(1, "observed"), value), len(path))), expected)
            for label, value, expected in (("valid", "42", "sat"), ("stale_forbidden", "0", "unsat"))]


class WrongRead(OrdinarySpec):
    def step(self, label, guard, patch):
        if ":complete_read_" in label:
            patch = dict(patch)
            key = next(k for k in patch if k.startswith("observed_"))
            patch[key] = f"(+ {patch[key]} 1)"
        return super().step(label, guard, patch)


def witnesses(m, evidence, prefix, wrong=False):
    results = []
    for op, number, success in (("read", 1, None), ("store", 2, None), ("cas", 3, True), ("cas", 3, False)):
        if wrong and op != "read":
            continue
        read = op == "read"
        path = [f"core0:issue_{number}_line0", f"core0:ask_{'read' if read else 'write'}_line0",
                f"l0::dir:start_{'rqR' if read else 'rqW'}_c0", f"l0::dir:grant_{'E' if read else 'M'}_c0",
                f"l0::net:deliver_{'grS' if read else 'grM'}_c0", "l0::dir:accept_gack_c0"]
        target = neg(m.cpu(0, "busy"))
        if wrong:
            target = a(target, neg(eq(m.cpu(0, "observed"), memory(m, 0))))
        if success is not None:
            target = a(target, eq(m.cpu(0, "cas_success"), str(success).lower()))
        name = op + ("_success" if success is True else "_failure" if success is False else "")
        result = find_trace(m, evidence, prefix + "/" + name, path, target,
                            fixed_suffix=[f"core0:complete_{op}_line0"])
        results.append(dict(result, operation=name))
    return results


def run(output, cores=4, lines=(2, 3), variants=("MESI", "MOESI"), candidates=("baseline", "batch_ack"), timeout_ms=30000, lean=None):
    from verify_handoff import source_manifest
    with tracked_report(output) as finish:
        if (type(cores) is not int or cores < 1 or not lines or any(type(k) is not int or k < 1 for k in lines)
                or not variants or not set(variants) <= {"MESI", "MOESI"}
                or not candidates or not set(candidates) <= {"baseline", "batch_ack"}):
            raise ValueError("Positive counts required")
        manifest = source_manifest()
        kernel = check_kernel(output, lean)
        evidence = Evidence(output, timeout_ms)
        report = {"passed": True, "scope": "Ordinary-only finite-trace SC simulation premises; speculative transitions excluded. SMT encoding/results and the SMT-to-Lean interpretation are trusted.",
                  "models": [], "solver_version": evidence.version,
                  "linearization": "Architectural completion in global transition order; reference memory is payload[line][latest[line]].",
                  "fairness_required": False, "kernel_theorem": kernel}
        for k in lines:
            for variant in variants:
                for candidate in candidates:
                    print(f"SC simulation {variant} {cores}x{k} {candidate}", flush=True)
                    model = OrdinarySpec(cores, k, variant, candidate)
                    original = HandoffSpec(cores, k, variant, candidate)
                    original_steps = dict(original.steps())
                    if any(original_steps.get(name) != step for name, step in model.steps()) or model.init() != original.init():
                        raise RuntimeError("Ordinary view must retain exact original formulas")
                    prefix = f"{variant.lower()}_{cores}c{k}l/{candidate}"
                    checks = [evidence.check(prefix + "/" + name, model.declarations(), goal)
                              for name, goal in simulation_goals(model).items()]
                    positive = witnesses(model, evidence, prefix + "/positive")
                    publication = publication_checks(model, evidence, prefix)
                    mutant = WrongRead(cores, k, variant, candidate)
                    negative = witnesses(mutant, evidence, prefix + "/wrong_read", wrong=True)
                    passed = all(c["passed"] for c in checks + publication) and all(w["reachable"] for w in positive + negative)
                    report["models"].append({"cores": cores, "lines": k, "variant": variant, "candidate": candidate,
                                             "passed": passed, "checks": checks, "positive_witnesses": positive,
                                             "publication_sanity": publication,
                                             "reachable_negative_controls": negative,
                                             "ordinary_step_formulas_unchanged": True,
                                             "excluded_speculative_steps": [name for name, _ in original.delta_steps()],
                                             "transition_labels": [name for name, _ in model.steps()]})
                    report["passed"] &= passed
                    print(f"  {'PASS' if passed else 'UNPROVED'}: {len(checks)} checks", flush=True)
        files = manifest | {kernel["source"]: kernel["sha256"]}
        if any(hashlib.sha256((ROOT / path).read_bytes()).hexdigest() != digest for path, digest in files.items()):
            raise RuntimeError("Sources changed during SC run; rerun")
        report["source_sha256"] = manifest | {kernel["source"]: kernel["sha256"]}
        finish(report)
        return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cores", type=int, default=4)
    p.add_argument("--lines", type=int, nargs="+", default=[2, 3])
    p.add_argument("--variant", choices=["MESI", "MOESI", "both"], default="both")
    p.add_argument("--candidate", choices=["baseline", "batch_ack", "both"], default="both")
    p.add_argument("--output-dir", type=Path, required=True)
    p.add_argument("--lean")
    p.add_argument("--timeout-ms", type=int, default=30000)
    args = p.parse_args()
    result = run(args.output_dir, args.cores, args.lines,
                 ("MESI", "MOESI") if args.variant == "both" else (args.variant,),
                 ("baseline", "batch_ack") if args.candidate == "both" else (args.candidate,), args.timeout_ms, lean=args.lean)
    sys.exit(0 if result["passed"] else 1)
