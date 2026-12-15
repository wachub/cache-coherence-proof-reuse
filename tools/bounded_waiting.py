#!/usr/bin/env python3
"""Fresh concrete proof obligations for conditional bounded waiting.

The mathematical lifting argument is in docs/BOUNDED_WAITING.md.
No scheduling or protocol transitions are changed. Bounds are conservative,
not optimized, and scheduler parameters are assumptions rather than results.
"""
import argparse
import hashlib
import json
from pathlib import Path

from handoff_contracts import a
from handoff_evidence import Evidence
from starvation_verify import StarvationSpec, pending_rank, premises, completion_witnesses
from verify_handoff import full_goals, source_manifest
from proof_run import tracked_report

ROOT = Path(__file__).resolve().parents[1]


def bounds(cores, internal_window, ask_window, completion_opportunities):
    values = (cores, internal_window, ask_window, completion_opportunities)
    if any(type(x) is not int or x < 1 for x in values):
        raise ValueError("All counts and scheduler parameters must be positive integers")
    service_events = (cores + 1) * (9 + 4 * cores)
    grant_steps = internal_window * service_events
    opportunity_window = ask_window + grant_steps + 1
    return {
        "pending_rank_upper_bound": service_events - 1,
        "line_service_events_to_grant": service_events,
        "global_steps_pending_to_grant": grant_steps,
        "global_steps_busy_to_completion": completion_opportunities * opportunity_window,
        "opportunity_window_states": opportunity_window,
    }


def rank_bound_goals(model):
    limit = bounds(model.n, 1, 1, 1)["pending_rank_upper_bound"]
    return {
        f"line{line}_core{core}_pending_rank_upper_bound": a(
            model.inv(), model.pl(line, "pending", core),
            f"(> {pending_rank(model, line, core)} {limit})"
        )
        for line in range(model.k) for core in range(model.n)
    }


def arithmetic_goals():
    # Ghost counter increments only on line-service events before the grant.
    # Its sum with the rank cannot grow during the same pending episode.
    declarations = "\n".join(
        f"(declare-const {name} Int)" for name in ("r", "rn", "used", "usedn", "initial")
    )
    pre = a("(>= r 0)", "(>= rn 0)", "(>= used 0)", "(<= (+ r used) initial)")
    return declarations, {
        "nonservice_preserves_budget": a(
            pre, "(<= rn r)", "(= usedn used)", "(> (+ rn usedn) initial)"
        ),
        "service_preserves_budget": a(
            pre, "(< rn r)", "(= usedn (+ used 1))", "(> (+ rn usedn) initial)"
        ),
        "too_many_services_impossible": a(
            "(>= r 0)", "(<= (+ r used) initial)", "(> used initial)"
        ),
    }


def run(output, cores=4, lines=(2, 3), variants=("MESI", "MOESI"),
        candidates=("baseline", "batch_ack"), internal_window=1, ask_window=1,
        completion_opportunities=1, timeout_ms=30000):
    result_bounds = bounds(cores, internal_window, ask_window, completion_opportunities)
    if (not lines or any(type(k) is not int or k < 1 for k in lines)
            or not variants or not set(variants) <= {"MESI", "MOESI"}
            or not candidates or not set(candidates) <= {"baseline", "batch_ack"}
            or type(timeout_ms) is not int or timeout_ms < 1):
        raise ValueError("Invalid concrete configuration or solver timeout")
    output = Path(output)
    with tracked_report(output) as finish:
        manifest = source_manifest()
        evidence = Evidence(output, timeout_ms)
        decl, arithmetic = arithmetic_goals()
        abstract = [evidence.check("arithmetic/" + name, decl, goal)
                    for name, goal in arithmetic.items()]
        report = {
            "passed": all(r["passed"] for r in abstract),
            "scope": "Fresh SMT premises; mathematical bounded-waiting lifting argument; no Lean kernel check of this new theorem",
            "assumptions": {
                "internal_window": internal_window,
                "ask_window": ask_window,
                "completion_opportunities": completion_opportunities,
                "scheduler_contract": "Bounded line/ask scheduling and bounded completion opportunities as defined in docs/BOUNDED_WAITING.md",
            },
            "bounds": result_bounds,
            "elapsed_bounds_are_conditional": True,
            "protocol_scheduler_modified": False,
            "optimality_claimed": False,
            "solver_version": evidence.version,
            "arithmetic": abstract,
            "models": [],
        }
        for k in dict.fromkeys(lines):
            for variant in dict.fromkeys(variants):
                for candidate in dict.fromkeys(candidates):
                    model = StarvationSpec(cores, k, variant, candidate)
                    prefix = f"{variant.lower()}_{cores}c{k}l/{candidate}"
                    print("Checking bounded-waiting premises:", prefix, flush=True)
                    goals = full_goals(model) | premises(model) | rank_bound_goals(model)
                    declarations = model.declarations()
                    checks = [evidence.check(prefix + "/" + name, declarations, goal)
                              for name, goal in goals.items()]
                    init = evidence.check(prefix + "/initial_nonvacuity",
                                          declarations, model.init(), expected="sat")
                    witnesses = completion_witnesses(model, evidence, prefix)
                    passed = (all(r["passed"] for r in checks + [init])
                              and all(w["reachable"] for w in witnesses))
                    report["models"].append({
                        "cores": cores, "lines": k, "variant": variant,
                        "candidate": candidate, "passed": passed,
                        "checks": checks, "initial_nonvacuity": init,
                        "witnesses": witnesses,
                    })
                    report["passed"] &= passed
        if any(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest
               for name, digest in manifest.items()):
            raise RuntimeError("Proof sources changed during verification")
        report["source_sha256"] = manifest
        finish(report)
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cores", type=int, default=4)
    parser.add_argument("--lines", type=int, nargs="+", default=[2, 3])
    parser.add_argument("--variant", choices=("MESI", "MOESI", "both"), default="both")
    parser.add_argument("--candidate", choices=("baseline", "batch_ack", "both"), default="both")
    parser.add_argument("--internal-window", type=int, required=True)
    parser.add_argument("--ask-window", type=int, required=True)
    parser.add_argument("--completion-opportunities", type=int, required=True)
    parser.add_argument("--timeout-ms", type=int, default=30000)
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()
    report = run(args.output_dir, args.cores, args.lines,
                 ("MESI", "MOESI") if args.variant == "both" else (args.variant,),
                 ("baseline", "batch_ack") if args.candidate == "both" else (args.candidate,),
                 args.internal_window, args.ask_window, args.completion_opportunities,
                 args.timeout_ms)
    print(json.dumps({"passed": report["passed"], "conditional_bounds": report["bounds"]}, indent=2))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
