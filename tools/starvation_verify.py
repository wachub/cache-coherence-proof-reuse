"""Concrete premises for a general conditional starvation-freedom theorem.

These queries refer to actual MESI/MOESI transitions, not a finite lasso model.
The global temporal proof is maintained separately in proofs/Starvation.lean.
"""
from handoff_contracts import HandoffSpec, a, o, neg, eq
from liveness_verify import transaction_rank, capture_protocol_guards, is_service
from progress_v16_verify import rr_distance, nextify_formula
from handoff_evidence import parse_sexprs, substitute
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
PROOF_THEOREMS = {
    "Starvation.lean": ("cache_starvation_free", "first_request_completion"),
    "StarvationState.lean": ("state_machine_starvation_free", "command_identity_until_completion"),
    "StarvationCounterexamples.lean": ("absent_internal_fairness_allows_starvation", "weak_completion_fairness_is_insufficient"),
}


def check_temporal_kernel(output, lean=None):
    executable = lean or os.environ.get("LEAN_BIN") or shutil.which("lean")
    if not executable:
        raise RuntimeError("Lean is required for the temporal theorem. Set LEAN_BIN or pass --lean; SMT-only results are not a temporal certificate.")
    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    version = subprocess.run([str(executable), "--version"], capture_output=True, text=True, timeout=15, check=True).stdout.strip()
    sources = [ROOT / "proofs" / name for name in PROOF_THEOREMS]
    results = []
    for source in sources:
        text = source.read_text()
        if re.search(r"\b(sorry|admit)\b|^\s*(axiom|constant)\s", text, re.M):
            raise RuntimeError("Unproved declarations are forbidden in temporal proof sources")
        command = [str(executable)]
        if source.name == "Starvation.lean":
            command += ["-o", str(output / "Starvation.olean")]
        command.append(str(source))
        env = dict(os.environ, LEAN_PATH=str(output.resolve()))
        done = subprocess.run(command, env=env, cwd=ROOT, capture_output=True, text=True, timeout=90)
        (output / (source.stem + ".stdout")).write_text(done.stdout + done.stderr)
        if done.returncode:
            raise RuntimeError(f"Lean proof check failed: {source.name}\n{done.stdout}{done.stderr}")
        matches = []
        for theorem in PROOF_THEOREMS[source.name]:
            match = re.search(r"'CacheStarvation\." + re.escape(theorem) + r"' depends on axioms: \[([^]]*)\]", done.stdout)
            if not match:
                raise RuntimeError(f"Lean did not report the checked theorem's dependencies: {theorem}")
            matches.append(match.group(1))
        axioms = {x.strip() for group in matches for x in group.split(",") if x.strip()}
        if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError(f"Unexpected temporal proof axioms: {sorted(axioms)}")
        results.append({"file": str(source.relative_to(ROOT)), "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                        "axioms": sorted(axioms), "passed": True, "stdout": str((output / (source.stem + '.stdout')).name)})
    return {"passed": True, "prover": version, "theorem": "CacheStarvation.state_machine_starvation_free", "sources": results,
            "scope": "General conditional infinite-trace and state-machine theorem; concrete SMT formula interpretation and solver validity are trusted, not replayed in Lean"}


def explicit_successor(model, step):
    """Extract assignments from the actual full transition; no missing frames.

    Only top-level conjunctions and direct next-variable assignments qualify.
    Opaque/cyclic next-state constraints are rejected, not guessed away.
    """
    parsed = parse_sexprs(step)
    if len(parsed) != 1:
        raise ValueError("Expected one transition formula")
    names = {model.v(key, True) for key in model.keys}
    assignments = {}
    def render(tree):
        return "(" + " ".join(map(render, tree)) + ")" if isinstance(tree, list) else tree
    def has_next(tree):
        return any(has_next(x) for x in tree) if isinstance(tree, list) else tree in names
    def visit(tree):
        if not isinstance(tree, list) or not tree:
            return
        if tree[0] == "and":
            for item in tree[1:]:
                visit(item)
        elif len(tree) == 3 and tree[0] == "=" and isinstance(tree[1], str) and tree[1] in names:
            if has_next(tree[2]):
                raise ValueError("Next-state-dependent assignment in enabledness witness")
            value = render(tree[2])
            if tree[1] in assignments and assignments[tree[1]] != value:
                raise ValueError("Conflicting next-state assignments")
            assignments[tree[1]] = value
    visit(parsed[0])
    if set(assignments) != names:
        raise ValueError("Transition does not provide every next-state frame")
    return assignments


class StarvationSpec(HandoffSpec):
    """Proof-only strengthening: the active grant serves the current CPU op.

    An acknowledgement of an older transaction can coexist with a newly queued
    request, so the clause deliberately applies only after that queue is consumed.
    Transition formulas and initialization are inherited unchanged.
    """
    def inv(self, nxt=False):
        clauses = []
        for line in range(self.k):
            for core in range(self.n):
                queued = o(*(self.pl(line, field, core, nxt=nxt) for field in ("rqR", "rqW")))
                own = a(self.pl(line, "pending", core, nxt=nxt),
                        eq(self.pl(line, "tx", nxt=nxt), str(core)), neg(queued))
                kind = self.pl(line, "kind", nxt=nxt)
                op = self.cpu(core, "op", nxt)
                compatible = o(a(o(eq(kind, "1"), eq(kind, "3")), eq(op, "1")),
                               a(eq(kind, "2"), o(eq(op, "2"), eq(op, "3"))))
                clauses.append(f"(=> {own} {compatible})")
        return a(super().inv(nxt), *clauses)


def pending_rank(m, line, core, nxt=False):
    queued = o(*(m.pl(line, field, core, nxt=nxt) for field in ("rqR", "rqW")))
    service_rank = m.map_line(transaction_rank(m.p, nxt), line)
    distance = rr_distance(m.v(f"l{line}__rr_turn", nxt), str(core), str(m.n))
    stride = 9 + 4 * m.n
    return f"(ite {queued} (+ {stride} (* {stride} {distance}) {service_rank}) {service_rank})"


def premises(m):
    steps = dict(m.steps())
    if len(steps) != len(m.steps()):
        raise ValueError("Duplicate transitions")
    inv = m.inv()
    stutter = a(*(eq(m.v(key, True), m.v(key)) for key in m.keys))
    transition = o(m.T(), stutter)
    guards, _ = capture_protocol_guards(m.p)
    frontend = m.effective_frontend_guards()
    goals = {}
    event_guards = {name: guard for name, guard in frontend.items()
                    if ":ask_" in name or ":complete_" in name}
    for line in range(m.k):
        prefix = f"l{line}::"
        internal = o(*(step for label, step in steps.items()
                       if label.startswith(prefix) and (is_service(label[len(prefix):]) or label.startswith(prefix + "dir:start_"))))
        enabled_parts = []
        for label, guard in guards.items():
            if is_service(label):
                enabled_parts.append(m.map_line(guard, line))
                event_guards[prefix + label] = m.map_line(guard, line)
            elif label.startswith("dir:start_"):
                core = int(label.rsplit("_c", 1)[1])
                enabled_parts.append(a(m.map_line(guard, line), m._rr_selected(line, core)))
                event_guards[prefix + label] = enabled_parts[-1]
        enabled = o(*enabled_parts)
        for core in range(m.n):
            pending = m.pl(line, "pending", core)
            pending_next = m.pl(line, "pending", core, nxt=True)
            rank, rank_next = pending_rank(m, line, core), pending_rank(m, line, core, True)
            grant = o(steps[prefix + f"net:deliver_grS_c{core}"], steps[prefix + f"net:deliver_grM_c{core}"])
            complete_enabled = o(*(g for name, g in frontend.items() if name.startswith(f"core{core}:complete_")))
            key = f"line{line}_core{core}_"
            goals[key + "pending_rank_nonnegative"] = a(inv, pending, f"(< {rank} 0)")
            goals[key + "pending_rank_nonincreasing"] = a(inv, pending, transition, pending_next, f"(> {rank_next} {rank})")
            goals[key + "internal_strictly_decreases_pending_rank"] = a(inv, pending, internal, pending_next, f"(>= {rank_next} {rank})")
            goals[key + "pending_enables_internal"] = a(inv, pending, neg(enabled))
            goals[key + "pending_persists_until_grant"] = a(inv, pending, transition, neg(grant), neg(pending_next))
            goals[key + "grant_enables_completion"] = a(inv, pending, grant, neg(nextify_formula(m, complete_enabled)))
    for core in range(m.n):
        busy = m.cpu(core, "busy")
        busy_next = m.cpu(core, "busy", True)
        pending = o(*(m.pl(line, "pending", core) for line in range(m.k)))
        ask_enabled = o(*(g for label, g in frontend.items() if label.startswith(f"core{core}:ask_")))
        complete_enabled = o(*(g for label, g in frontend.items() if label.startswith(f"core{core}:complete_")))
        asks = o(*(s for label, s in steps.items() if label.startswith(f"core{core}:ask_")))
        completes = o(*(s for label, s in steps.items() if label.startswith(f"core{core}:complete_")))
        issues = o(*(s for label, s in steps.items()
                     if label.startswith((f"core{core}:issue_", f"core{core}:spec_replay_"))))
        pending_next = o(*(m.pl(line, "pending", core, nxt=True) for line in range(m.k)))
        key = f"core{core}_"
        goals[key + "busy_persists_until_completion"] = a(inv, busy, transition, neg(completes), neg(busy_next))
        goals[key + "completion_clears_busy"] = a(inv, completes, busy_next)
        goals[key + "busy_excludes_reissue"] = a(inv, busy, issues)
        goals[key + "busy_epoch_preserves_command"] = a(inv, busy, transition, busy_next,
            neg(a(*(eq(m.cpu(core, field, True), m.cpu(core, field))
                    for field in ("op", "target", "expected", "newval")))))
        goals[key + "busy_without_pending_enables_ask_or_complete"] = a(inv, busy, neg(pending), neg(o(ask_enabled, complete_enabled)))
        goals[key + "ask_creates_pending"] = a(inv, busy, asks, neg(pending_next))
    for name, guard in event_guards.items():
        step = steps[name]
        successor = explicit_successor(m, step)
        key = name.replace(":", "_")
        goals[key + "_guard_has_actual_successor"] = a(inv, guard, neg(substitute(step, successor)))
        goals[key + "_actual_step_has_guard"] = a(inv, step, neg(guard))
    return goals


def completion_witnesses(model, evidence, prefix):
    from handoff_evidence import find_trace
    quiet = a(*(neg(model.cpu(c, "busy")) for c in range(model.n)),
              *(eq(model.pl(l, "tx"), "(- 1)") for l in range(model.k)),
              *(neg(model.pl(l, field, c)) for l in range(model.k) for c in range(model.n)
                for field in ("pending", "rqR", "rqW", "inv", "recall", "ack", "wb", "grS", "grM", "gack")))
    witnesses = []
    for op, number, success in (("read", 1, None), ("store", 2, None), ("cas", 3, True), ("cas", 3, False)):
        read = op == "read"
        path = [f"core0:issue_{number}_line0", f"core0:ask_{'read' if read else 'write'}_line0",
                f"l0::dir:start_{'rqR' if read else 'rqW'}_c0", f"l0::dir:grant_{'E' if read else 'M'}_c0",
                f"l0::net:deliver_{'grS' if read else 'grM'}_c0", "l0::dir:accept_gack_c0"]
        goal = quiet if success is None else a(quiet, eq(model.cpu(0, "cas_success"), str(success).lower()))
        name = op + ("_success" if success is True else "_failure" if success is False else "")
        witness = find_trace(model, evidence, prefix + "/witness_" + name, path, goal,
                             fixed_suffix=[f"core0:complete_{op}_line0"])
        witnesses.append(dict(witness, operation=name))
    return witnesses


def run(output, cores=4, lines=(2, 3), variants=("MESI", "MOESI"), candidates=("baseline", "batch_ack"),
        timeout_ms=30000, lean=None):
    from handoff_evidence import Evidence
    from verify_handoff import full_goals, source_manifest
    from proof_run import tracked_report
    with tracked_report(output) as finish:
        if (type(cores) is not int or cores < 1 or not lines or any(type(l) is not int or l < 1 for l in lines)
                or not variants or not set(variants) <= {"MESI", "MOESI"}
                or not candidates or not set(candidates) <= {"baseline", "batch_ack"}
                or type(timeout_ms) is not int or timeout_ms <= 0):
            raise ValueError("Positive concrete counts and known backends are required")
        start = time.monotonic()
        root = Path(output)
        manifest = source_manifest()
        temporal = check_temporal_kernel(root / "lean", lean)
        evidence = Evidence(root, timeout_ms)
        report = {"passed": True, "temporal_theorem": temporal, "models": [],
                  "solver_version": evidence.version, "timeout_ms": timeout_ms, "seed": evidence.seed,
                  "fairness": ["WF per-line combined servicing/start event", "WF per-core ask event", "SF per-core completion event"],
                  "property": "Each busy architectural request eventually reaches its first completion event",
                  "scope": "Kernel-checked general temporal/state-machine theorem and fresh concrete SMT premises; concrete SMT encoding and solver validity are trusted, not kernel-replayed",
                  "speculation_scope": "Covers issued ordinary commands, issued FIFO stores and replayed reads; does not promise retirement of unconfirmed speculative work"}
        for k in dict.fromkeys(lines):
            for variant in dict.fromkeys(variants):
                for candidate in dict.fromkeys(candidates):
                    print(f"Checking starvation premises: {variant} {cores}x{k} {candidate}", flush=True)
                    model = StarvationSpec(cores, k, variant, candidate)
                    prefix = f"{variant.lower()}_{cores}c{k}l/{candidate}"
                    goals = full_goals(model) | premises(model)
                    checks = [evidence.check(prefix + "/" + name, model.declarations(), goal)
                              for name, goal in goals.items()]
                    original = HandoffSpec(cores, k, variant, candidate)
                    identity = model.init() == original.init() and model.declarations() == original.declarations() and model.T() == original.T()
                    if not identity:
                        raise RuntimeError("Starvation proof must not change protocol transitions")
                    witnesses = completion_witnesses(model, evidence, prefix)
                    # The old invariant misses CPU-op / active-transaction compatibility.
                    old_goal = premises(original)["line0_core0_grant_enables_completion"]
                    old_control = evidence.check(prefix + "/negative_old_invariant", original.declarations(), old_goal, expected="sat")
                    unfair = StarvationSpec(cores, k, variant, candidate)
                    unfair.unfair_arbiter = True
                    unfair_control = None
                    if cores > 1:
                        unfair_control = evidence.check(prefix + "/negative_unfair_arbiter", unfair.declarations(),
                            premises(unfair)["line0_core0_pending_rank_nonincreasing"], expected="sat")
                    controls = [old_control] + ([unfair_control] if unfair_control else [])
                    passed = all(r["passed"] for r in checks + controls) and all(w["reachable"] for w in witnesses)
                    item = {"cores": cores, "lines": k, "variant": variant, "edit": candidate,
                            "store_slots": 2, "speculative_reads": 1, "passed": passed,
                            "checks": checks, "witnesses": witnesses, "negative_controls": controls,
                            "unchanged_initialization_layout_transitions": identity,
                            "invariant_sha256": hashlib.sha256(model.inv().encode()).hexdigest()}
                    report["models"].append(item)
                    report["passed"] &= passed
                    (root / "progress.json").write_text(json.dumps(report, indent=2) + "\n")
                    print(f"  {'PASS' if passed else 'UNPROVED'}: {len(checks)} concrete obligations", flush=True)
        report["seconds"] = round(time.monotonic() - start, 4)
        # A long-running solver must not certify hashes from an edited copy of
        # the source instead of the code loaded at the start of this run.
        files = manifest | {s["file"]: s["sha256"] for s in temporal["sources"]}
        if any(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest for name, digest in files.items()):
            raise RuntimeError("Proof sources changed during the run; rerun with a stable source tree")
        report["source_sha256"] = manifest
        finish(report)
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cores", type=int, default=4)
    parser.add_argument("--lines", type=int, nargs="+", default=[2, 3])
    parser.add_argument("--variant", choices=("MESI", "MOESI", "both"), default="both")
    parser.add_argument("--candidate", choices=("baseline", "batch_ack", "both"), default="both")
    parser.add_argument("--timeout-ms", type=int, default=30000)
    parser.add_argument("--lean")
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()
    report = run(args.output_dir, args.cores, args.lines,
                 ("MESI", "MOESI") if args.variant == "both" else (args.variant,),
                 ("baseline", "batch_ack") if args.candidate == "both" else (args.candidate,),
                 args.timeout_ms, args.lean)
    print(json.dumps({"passed": report["passed"], "cases": len(report["models"]),
                      "seconds": report["seconds"], "temporal_prover": report["temporal_theorem"]["prover"]}, indent=2))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
