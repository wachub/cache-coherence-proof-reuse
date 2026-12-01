#!/usr/bin/env python3
"""Audit handoff assumptions and demonstrate guarded client-theorem reuse.

Every backend, bridge, macro and reachability obligation is freshly solved.
Only already checked, implementation-independent client lemmas are reused.
This is a fixed-configuration safety prototype, not full SC or temporal proof.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import resource
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from handoff_contracts import ClientContract, HandoffSpec, handoff_clauses, transition_diff, a, o, neg, eq
from handoff_evidence import Evidence, sha, macro_goals, find_trace, seeds, permission_bad
from cache_composition import (RULE_DECLARATIONS, rule_goal, contract_projection_goals,
                               ack_progress_goals, compose_applications, backend_safety_goals)
from line_composition import verify_symbolic_lines
from proof_run import tracked_report


EXPLANATIONS = {
    "ack_revokes_permission": "An acknowledgement is outstanding while its cache can still read, or has a pending grant.",
    "exclusive_reservation": "Writable permission or an exclusive grant overlaps another cache's readable or pending permission.",
    "current_grant_data": "A pending grant carries a version different from the current coherent version.",
    "current_readable_data": "A readable cache carries a stale version.",
    "latest_data_preserved": "No current memory copy, dirty cache, owner response or grant retains the latest version.",
    "response_transaction": "An outstanding response no longer belongs to a compatible live transaction.",
    "release_drains_messages": "The directory becomes idle with handoff messages or obligations still outstanding.",
    "grant_waits_for_revocation": "An exclusive grant is created before all tracked revocation obligations are discharged.",
    "ack_consumption_matches_obligation": "An acknowledgement is consumed without its matching active, revoked-cache obligation.",
}


def full_goals(m):
    return backend_safety_goals(m)


def run_goals(evidence, prefix, declarations, goals):
    return [evidence.check(f"{prefix}/{name}", declarations, goal) for name, goal in goals.items()]


def audit(m, baseline, evidence, prefix, reference=None):
    clauses = handoff_clauses(m)
    # The reference is a contract definition AND a previously successful audit.
    vocabulary_hash = sha(json.dumps(clauses, sort_keys=True))
    if reference is not None and (reference["vocabulary_sha256"] != vocabulary_hash
                                  or not reference["compatible"]):
        raise ValueError("Reference contract changed or was not established; revalidate the reference")
    goals = {name: a(m.inv(), m.T(), neg(clause)) for name, clause in clauses.items()}
    checked = run_goals(evidence, prefix + "/audit", m.declarations(), goals)
    lost = [r["name"].rsplit("/", 1)[1] for r in checked if r["status"] == "sat"]
    unproved = [r["name"].rsplit("/", 1)[1] for r in checked if r["status"] == "unknown"]
    diff = transition_diff(baseline, m)
    context_same = m.declarations() == baseline.declarations() and m.inv() == baseline.inv()
    labels = diff["changed"] + diff["added"] if context_same else list(dict(m.steps()))
    # If no formulas changed, never turn an unexpected aggregate failure into
    # an empty localization report.
    if lost and not labels:
        labels = list(dict(m.steps()))
    localized = {}
    steps = dict(m.steps())
    for name in lost:
        localized[name] = []
        for index, label in enumerate(labels):
            rec = evidence.check(f"{prefix}/localize/{name}_{index}", m.declarations(),
                                 a(m.inv(), steps[label], neg(clauses[name])), expected="sat")
            if rec["status"] in ("sat", "unknown"):
                localized[name].append({"transition": label, "status": rec["status"], "query": rec["query"]})
    return {"vocabulary_sha256": vocabulary_hash, "compatible": all(r["passed"] for r in checked),
            "lost_consumer_assumptions": lost, "unproved": unproved, "checks": checked,
            "transition_diff": diff, "invariant_and_layout_unchanged": context_same,
            "localized": localized,
            "interpretation": "one-step guarantees under the reference invariant; SAT is not yet reachability"}


def source_manifest():
    paths = {Path(__file__).resolve()}
    for module in list(sys.modules.values()):
        filename = getattr(module, "__file__", None)
        if filename:
            path = Path(filename).resolve()
            if path.is_relative_to(ROOT) and path.suffix == ".py":
                paths.add(path)
    return {str(path.relative_to(ROOT)): sha(path.read_text()) for path in sorted(paths)}


def positive_witness(m, evidence, prefix):
    suffix = ["l0::net:deliver_inv_c0", "l0::net:deliver_inv_c1",
              "l0::dir:accept_ack_pair_c0_c1", "l0::dir:grant_M_c2",
              "l0::net:deliver_grM_c2", "l0::dir:accept_gack_c2", "core2:complete_store_line0"]
    target = a(m.inv(), eq(m.pl(0, "mode", 2), "2"), eq(m.pl(0, "latest"), "1"),
               eq("(select payload_0 l0__latest)", "11"))
    return find_trace(m, evidence, prefix + "/positive_handoff", seeds("batch_ack"), target,
                      fixed_suffix=suffix)


def negative_witness(m, evidence, prefix, audited):
    # Search for ANY failed clause after the scenario prefix, rather than
    # hardcoding which changed transition or cache causes the failure.
    clauses = handoff_clauses(m)
    target = neg(a(*(clauses[name] for name in audited["lost_consumer_assumptions"])))
    changed = audited["transition_diff"]["changed"] + audited["transition_diff"]["added"]
    trace = find_trace(m, evidence, prefix + "/counterexample", seeds(m.edit), target,
                       transition_target=True, changed_labels=changed, max_suffix=2)
    result = {"contract_counterexample": trace}
    if m.edit in ("early_ack", "early_grant"):
        # Starting from the *solver-selected* violation, continue with all
        # actual transitions to seek a stable-state permission conflict.
        if trace["reachable"]:
            result["permission_counterexample"] = find_trace(
                m, evidence, prefix + "/permission_failure", trace["path"], permission_bad(m), max_suffix=6)
    return result


def report_markdown(report):
    lines = ["# Ownership-handoff audit and client-proof reuse", "",
             f"Z3 `{report['solver_version']}`; Python `{report['python_version']}`. "
             f"Suite passed: **{report['passed']}**.", "",
             "The local safety composition rule is solver checked. Each derived cache completion cites its rule, projection, bridge and client lemma artifacts.",
             "The abstract client line rule uses symbolic indices for any finite positive line count at the configured core count; concrete backend checks remain per selected count.",
             "Handoff contracts supply the next client invariant; pair-ack enabledness and wait-count descent are checked locally.",
             "These are not a mechanization of Abadi–Lamport's temporal composition theorem, a global deadlock proof or a global liveness proof.", "",
             "The contract vocabulary and scenario prefixes are authored. Guarantee checks, "
             "formula diffs, failing-transition localization and bounded suffix selection are automatic.", "",
             "| Model | Edit | Contract | Fresh safety/bridges | Client lemmas reused | Reachable evidence |",
             "|---|---|---|---|---:|---|"]
    for item in report["models"]:
        evidence = item.get("witness", {})
        if item["edit"] == "baseline":
            reach = "—"
        elif item["edit"] == "batch_ack":
            reach = f"SAT, {evidence.get('steps', '?')} steps"
        else:
            trace = evidence.get("contract_counterexample", {})
            reach = f"{trace.get('status', 'missing')}, {trace.get('steps', '?')} steps"
        lines.append(f"| {item['variant']} {item['cores']}×{item['lines']} | {item['edit']} | "
                     f"{'pass' if item['audit']['compatible'] else 'rejected'} | "
                     f"{item.get('fresh_gates_passed', 'not certified')} | "
                     f"{item.get('client_lemmas_reused', 0)} | {reach} |")
    lines.extend(["", "## Detected assumption changes", ""])
    for item in report["models"]:
        if not item["audit"]["lost_consumer_assumptions"]:
            continue
        lines.append(f"### {item['variant']} {item['cores']}×{item['lines']} — {item['edit']}")
        lines.append("")
        for name in item["audit"]["lost_consumer_assumptions"]:
            labels = [x["transition"] for x in item["audit"]["localized"][name] if x["status"] == "sat"]
            lines.append(f"- **{name}**: {EXPLANATIONS[name]} Localized to: " + ", ".join(f"`{x}`" for x in labels) + ".")
        trace = item.get("witness", {}).get("contract_counterexample", {})
        if trace.get("reachable"):
            lines.extend(["", "Solver-selected suffix after the documented reachable seed:", "",
                          "```text", *trace["path"][trace["seed_steps"]:], "```", ""])
        path = item.get("witness", {}).get("permission_counterexample", {})
        if path.get("reachable"):
            lines.append(f"A further search reaches a writable/readable permission conflict in {path['steps']} total steps.")
            lines.append("")
    lines.extend(["## Scope and reuse rule", "",
                  "For each accepted backend, fresh initialization and complete induction establish I. "
                  "Fresh projection checks establish I ⇒ K. Each actual CPU completion is freshly "
                  "checked against its abstract client operation. The unchanged local lemma "
                  "K ∧ ClientStep ⇒ K′ ∧ Result is then applied without re-solving that lemma. "
                  "This proves selected local read/store/CAS properties, not whole-program SC.", "",
                  "Reuse requires identical complete client queries, solver settings/version and intact "
                  "local evidence, plus successful fresh producer/bridge gates. Backend transition "
                  "formulas differ for the batch edit. The separately checked macro expansion relates "
                  "each batched acknowledgement to two old steps; no invariant is assumed for that check.", "",
                  "All configurations retain two speculative stores and one speculative read per core, "
                  "one active architectural operation per core and one directory transaction per line. "
                  "Messages are abstract per-core slots; loss, duplication, finite identifiers/wraparound "
                  "and independent interlevel message traffic are not modeled. No fairness is needed "
                  "for these safety checks. The v2.1 atomic hierarchy is not used.", "",
                  "Seeded bounded searches are not exhaustive reachability or shortest-trace proofs. "
                  "Early release is demonstrated as a contract violation, not asserted to cause data "
                  "corruption. No global liveness, full SC trace refinement, arbitrary-core theorem, "
                  "independently checked SMT certificates or production-protocol adapter is claimed.", "",
                  "## Measurements", "",
                  f"Wall time: {report['seconds']} s. Process peak RSS: {report['peak_rss_kib']} KiB "
                  "(whole run, not per query).", "",
                  f"Client queries initially solved: {report['client_lemmas_initially_solved']}. "
                  f"Subsequent client-theorem applications without solver calls: {report['client_lemmas_reused']}. "
                  "All producer/bridge and full-induction queries are fresh. No speedup is inferred "
                  "from this small workload; the client lemmas are inexpensive.", ""])
    return "\n".join(lines)


def run(output, cores=4, lines=(2, 3), variants=("MESI", "MOESI"), check_mutants=True,
        timeout_ms=30000, candidate="batch_ack"):
    with tracked_report(output) as finish:
        report = _run(output, cores, lines, variants, check_mutants, timeout_ms, candidate)
        finish(report)
        return report


def _run(output, cores=4, lines=(2, 3), variants=("MESI", "MOESI"), check_mutants=True,
         timeout_ms=30000, candidate="batch_ack"):
    if cores < 3 or not lines or any(k < 1 for k in lines) or not variants:
        raise ValueError("This witness suite requires >=3 cores and positive line counts")
    if candidate not in ("baseline", "batch_ack"):
        raise ValueError("Unknown candidate backend")
    start = time.monotonic()
    evidence = Evidence(output, timeout_ms)
    rule = evidence.check("composition_rule/local_safety", RULE_DECLARATIONS, rule_goal())
    controls = [evidence.check(f"composition_rule/missing_{premise}", RULE_DECLARATIONS,
                              rule_goal(omit=premise), expected="sat")
                for premise in ("projection", "bridge", "client")]
    if not rule["passed"] or not all(r["passed"] for r in controls):
        raise RuntimeError("Local composition rule or its negative controls failed")
    symbolic_lines = verify_symbolic_lines(evidence, cores)
    if not symbolic_lines["passed"]:
        raise RuntimeError("Arbitrary-line abstract client composition failed")
    client = ClientContract(cores)
    client_goals = client.goals()
    original = {name: evidence.check(f"client_reference/{name}", client.declarations(), goal)
                for name, goal in client_goals.items()}
    if not all(r["passed"] for r in original.values()):
        raise RuntimeError("Reference client proof failed")
    report = {"solver_version": evidence.version, "python_version": sys.version.split()[0],
              "timeout_ms": timeout_ms, "seed": evidence.seed, "models": [],
              "client_operations": ["read", "store", "cas"], "candidate": candidate,
              "composition_rule": rule, "rule_negative_controls": controls,
              "symbolic_lines": symbolic_lines,
              "composition_scope": "Solver-checked local safety rule; not the full temporal Abadi–Lamport theorem",
              "progress_scope": "Pair-ack enabledness and wait-count descent only; global deadlock/liveness unproved",
              "client_lemmas_initially_solved": len(original), "client_lemmas_reused": 0,
              "source_sha256": source_manifest(), "passed": True}
    first = True
    for k in lines:
        for variant in variants:
            baseline = HandoffSpec(cores, k, variant, "baseline")
            reference = None
            edits = ["baseline"] if candidate == "baseline" else ["baseline", "batch_ack"]
            if check_mutants:
                edits += ["early_ack", "early_grant", "early_release", "drop_dirty"]
            for edit in edits:
                prefix = f"{variant.lower()}_{cores}c{k}l/{edit}"
                print(f"Checking {prefix}", flush=True)
                m = HandoffSpec(cores, k, variant, edit)
                audited = audit(m, baseline, evidence, prefix, reference)
                item = {"cores": cores, "lines": k, "variant": variant, "edit": edit,
                        "store_slots": 2, "speculative_reads": 1, "audit": audited,
                        "transition_count": len(m.steps()),
                        "transition_sha256": sha(m.T()), "invariant_sha256": sha(m.inv())}
                if edit in ("baseline", "batch_ack"):
                    item["initial_state"] = evidence.check(prefix + "/initial_reachable", m.declarations(),
                                                           m.init(), expected="sat")
                    gates = [rule, *symbolic_lines["checks"], *audited["checks"]]
                    gates += run_goals(evidence, prefix + "/full", m.declarations(), full_goals(m))
                    gates += run_goals(evidence, prefix + "/bridge", m.declarations(), client.bridge_goals(m))
                    contract_supply = run_goals(evidence, prefix + "/contract_supply", m.declarations(),
                                               contract_projection_goals(client, m))
                    gates += contract_supply
                    item["contract_supply"] = contract_supply
                    if edit == "batch_ack":
                        gates += run_goals(evidence, prefix + "/macro", m.declarations(), macro_goals(baseline, m))
                        item["witness"] = positive_witness(m, evidence, prefix)
                        local_progress = run_goals(evidence, prefix + "/local_progress", m.declarations(), ack_progress_goals(m))
                        gates += local_progress
                        item["local_progress"] = local_progress
                    item["fresh_gates_passed"] = all(r["passed"] for r in gates) and item["initial_state"]["passed"]
                    item["gates"] = gates
                    # No client reuse is authorized if even one fresh gate fails.
                    item["client_lemmas_reused"] = 0
                    if item["fresh_gates_passed"] and (edit == "baseline" or item["witness"]["reachable"]):
                        if not first:
                            item["client_proofs"] = [evidence.reuse(f"{prefix}/client/{name}",
                                client.declarations(), goal, original[name], gates)
                                for name, goal in client_goals.items()]
                            item["client_lemmas_reused"] = len(original)
                        else:
                            item["client_proofs"] = list(original.values())
                            first = False
                        item["composition_applications"] = compose_applications(
                            evidence, client, m, prefix, rule, item["client_proofs"], gates)
                    item["passed"] = item["fresh_gates_passed"] and (
                        edit == "baseline" or item["witness"]["reachable"])
                    if edit == "baseline":
                        if not item["passed"]:
                            raise RuntimeError(f"Reference backend failed: {prefix}")
                        reference = audited
                    report["client_lemmas_reused"] += item["client_lemmas_reused"]
                else:
                    item["client_lemmas_reused"] = 0
                    item["witness"] = negative_witness(m, evidence, prefix, audited) if audited["lost_consumer_assumptions"] else {}
                    item["passed"] = bool(audited["lost_consumer_assumptions"]) and not audited["unproved"] and (
                        item["witness"].get("contract_counterexample", {}).get("reachable", False))
                    if edit in ("early_ack", "early_grant"):
                        item["passed"] &= item["witness"].get("permission_counterexample", {}).get("reachable", False)
                report["models"].append(item)
                report["passed"] &= item["passed"]
                # Persist progress, including failed/unknown checks, on every case.
                (evidence.root / "progress.json").write_text(json.dumps(report, indent=2) + "\n")
                print(f"  {'PASS' if item['passed'] else 'FAIL'}: lost={audited['lost_consumer_assumptions']}; "
                      f"reused={item['client_lemmas_reused']}", flush=True)
    report["seconds"] = round(time.monotonic() - start, 4)
    report["peak_rss_kib"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    report["records"] = evidence.records
    report["source_sha256"] = source_manifest()
    (evidence.root / "REPORT.md").write_text(report_markdown(report))
    return report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cores", type=int, default=4)
    ap.add_argument("--lines", type=int, nargs="+", default=[2, 3])
    ap.add_argument("--variant", choices=("MESI", "MOESI", "both"), default="both")
    ap.add_argument("--check-mutants", action="store_true")
    ap.add_argument("--candidate", choices=("baseline", "batch_ack"), default="batch_ack",
                    help="Check the baseline only, or compare it with pairwise acknowledgement handling")
    ap.add_argument("--no-cache", action="store_true", help="Explicit release flag; backend checks are always fresh. In-run client-theorem reuse remains measured.")
    ap.add_argument("--timeout-ms", type=int, default=30000)
    ap.add_argument("--output-dir", type=Path, default=ROOT / "artifacts/handoff_contracts")
    args = ap.parse_args()
    variants = ("MESI", "MOESI") if args.variant == "both" else (args.variant,)
    report = run(args.output_dir, args.cores, args.lines, variants, args.check_mutants,
                 args.timeout_ms, args.candidate)
    print(json.dumps({key: report[key] for key in (
                  "passed", "solver_version", "seconds", "client_lemmas_initially_solved", "client_lemmas_reused")}, indent=2))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
