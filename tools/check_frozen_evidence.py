#!/usr/bin/env python3
"""Validate the recorded C26-C28 evidence and current source bindings.

This does not run SMT queries or independently check UNSAT proof objects.
For a new controller, use isolated research branches and fresh proof gates.
"""
import csv
import hashlib
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / "proofs/evidence/frozen-integrated-induction"
TOOLS = ROOT / "tools"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise SystemExit(f"Frozen evidence validation failed: {message}")


def load(name):
    return json.loads((EVIDENCE / (name + ".json")).read_text())


def hashes(expected, directory):
    for name, expected_sha in expected.items():
        require(digest(directory / name) == expected_sha, f"changed input: {name}")


def rows(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def check():
    manifest = json.loads((ROOT / "docs/frozen-evidence-manifest.json").read_text())
    hashes(manifest["files"], EVIDENCE)
    require(set(manifest["files"]) == {p.name for p in EVIDENCE.iterdir() if p.is_file()},
            "evidence file set differs from frozen milestone")
    induction, totality, progress, regression = (
        load(n) for n in ("integrated-coverage", "constructive-totality",
                          "bounded-progress-coverage", "integrated-regression")
    )
    for report in (induction, totality, progress, regression):
        hashes(report["source_sha256"], TOOLS)
        if isinstance(report.get("proof_sha256"), dict):
            hashes(report["proof_sha256"], TOOLS)
    require(digest(TOOLS / "verify_integrated_totality.py") == totality["proof_sha256"],
            "C27 verifier changed")
    require(induction["passed"] and induction["primary_obligations"] == 969
            and (induction["initialization"], induction["preservation"],
                 induction["nonvacuity"], induction["actual_scheduled_transition_cases"])
            == (11, 957, 1, 87)
            and sum(induction["coverage_counts"].values()) == 969
            and not induction["coverage_counts"].get("UNCLOSED", 0),
            "C26 coverage")
    irows = rows(EVIDENCE / "integrated-evidence.tsv")
    primary = [r for r in irows if r["stage"] == "induction"]
    require(len(primary) == len({r["query"] for r in primary}) == 969
            and {r["query"] for r in primary if r["status"] == "unknown"}
            == set(induction["resolved_unknowns"])
            and all(r["status"] in (r["expected"], "unknown") for r in primary),
            "C26 primary query index")
    require(totality["passed"] and totality["complete"]
            and totality["acyclic_witnesses"] == 87
            and totality["queries"] == len(totality["results"]) == 108
            and totality["status_counts"] == {"sat": 2, "unsat": 106}
            and all(r["passed"] and r["status"] == r["expected"] for r in totality["results"]),
            "C27 results")
    ind_sha = digest(EVIDENCE / "integrated-coverage.json")
    require(totality["induction_evidence_sha256"] == ind_sha
            and progress["preceding_proofs"] == {
                "induction_sha256": ind_sha,
                "totality_sha256": digest(EVIDENCE / "constructive-totality.json")
            }, "C26-C28 predecessor evidence bindings")
    prows = [r for p in sorted(EVIDENCE.glob("bounded-progress-index-*.tsv"))
             for r in rows(p)]
    require(progress["passed"] and progress["primary_obligations"] == 2492
            and len(prows) == len({r["primary_goal"] for r in prows}) == 2492
            and Counter(r["proof_route"] for r in prows) == progress["coverage_counts"]
            == {"direct": 2475, "decomposed": 17}, "C28 coverage")
    for name, count in (("bounded-progress-resolution", 29), ("bounded-progress-budget", 19)):
        report = load(name)
        require(report["passed"] and report["queries"] == len(report["results"]) == count
                and all(r["passed"] and r["status"] == r["expected"] for r in report["results"]),
                name)
    require(regression["passed_after_exact_query_replay"] and regression["checks"] == 3202
            and regression["status_counts"] == {"unsat": 3181, "sat": 21, "unknown": 0},
            "recorded 17-module regression")
    print("PASS: recorded C26-C28 files, exact model and verifier hashes, coverage, and predecessor bindings.")
    print("Recorded results only; no fresh SMT execution or independent proof-object validation.")


if __name__ == "__main__":
    check()
