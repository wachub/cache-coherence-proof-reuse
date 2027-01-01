"""Fail-closed aggregation of the five existing parameterized SMT summaries."""
import argparse
import hashlib
import json
import re
from pathlib import Path

LAYERS = {
    "progress": "Control rank",
    "bridge": "Guard bridge",
    "line": "Line induction",
    "refinement": "Actor projection",
    "multiline": "Multi-line and clock",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def collect(proof_dir, root):
    rows = []
    versions = set()
    for layer, label in LAYERS.items():
        directory = proof_dir / layer
        report = json.loads((directory / "summary.json").read_text())
        require(report.get("passed") is True, f"{layer}: failed report")
        solver = report.get("solver")
        require(isinstance(solver, str) and solver.strip(), f"{layer}: no solver version")
        versions.add(solver)
        checks = report.get("checks")
        require(isinstance(checks, list) and checks, f"{layer}: empty report")
        names = set()
        counts = {"sat": 0, "unsat": 0}
        for check in checks:
            name = check.get("name")
            require(isinstance(name, str) and bool(re.fullmatch(r"[A-Za-z0-9_-]+(?:/[A-Za-z0-9_-]+)*", name)), f"{layer}: invalid check name")
            require(name not in names, f"{layer}: duplicate check {name}")
            names.add(name)
            # The bridge/line/refinement runners omit expected; all their
            # checks are UNSAT by construction. The other two report it.
            expected = check.get("expected") if layer in {"progress", "multiline"} else check.get("expected", "unsat")
            status = check.get("status")
            require(expected in counts and status == expected and check.get("passed") is True,
                    f"{layer}/{name}: expected {expected}, got {status}")
            query = directory / (name + ".smt2")
            stdout = directory / (name + ".stdout")
            require(query.is_file() and query.stat().st_size > 0, f"{layer}/{name}: missing query")
            require(stdout.read_text().strip() == status, f"{layer}/{name}: stdout mismatch")
            if "sha256" in check:
                require(hashlib.sha256(query.read_bytes()).hexdigest() == check["sha256"], f"{layer}/{name}: query hash mismatch")
            counts[status] += 1
        # Ensure the reported list covers every emitted query and response.
        for suffix in (".smt2", ".stdout"):
            emitted = {p.relative_to(directory).as_posix()[:-len(suffix)] for p in directory.rglob("*" + suffix)}
            require(emitted == names, f"{layer}: {suffix} inventory mismatch")
        source = root / "tools" / f"parameterized_{layer}.py"
        rows.append({"layer": layer, "label": label, **counts, "checks": len(checks),
                     "source": source.relative_to(root).as_posix(),
                     "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()})
    require(len(versions) == 1, "inconsistent solver versions")
    return rows, versions.pop()


def write_evidence(output_dir, rows, solver, metadata):
    total = {key: sum(row[key] for row in rows) for key in ("sat", "unsat", "checks")}
    evidence = {**metadata, "solver": solver, "timeout_ms_per_query": 30000,
                "scope": "Five parameterized layers; not full system or independent temporal proof",
                "layers": rows, "total": total}
    # Fixed labels, integers and validated hexadecimal commit strings only.
    # Reused evidence must never be presented as a new SMT run.
    mode = metadata.get("replay_mode", "fresh")
    require(mode in {"fresh", "reuse"}, "invalid replay mode")
    commit = metadata["source_commit"]
    require(bool(re.fullmatch(r"[0-9a-f]{40}", commit)), "invalid source SHA")
    caption = ("Fresh expected SMT outcomes" if mode == "fresh"
               else "Validated cached SMT outcomes")
    lines = [r"\begin{table}", f"\\caption{{{caption} for the five-layer replay (source \\texttt{{{commit[:8]}}}).}}",
             r"\label{tab:fresh-smt}", r"\centering", r"\begin{tabular}{lrrr}",
             r"\hline", r"Layer & UNSAT & SAT & Total \\", r"\hline"]
    for row in rows:
        lines.append(f"{row['label']} & {row['unsat']} & {row['sat']} & {row['checks']} " + r"\\")
    lines.extend([r"\hline", f"Total & {total['unsat']} & {total['sat']} & {total['checks']} " + r"\\", r"\hline", r"\end{tabular}", r"\end{table}", ""])
    output_dir.mkdir(parents=True, exist_ok=True)
    (output_dir / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n")
    (output_dir / "evidence.tex").write_text("\n".join(lines))
    return evidence


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof-dir", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--commit", required=True)
    args = parser.parse_args()
    require(bool(re.fullmatch(r"[0-9a-f]{40}", args.commit)), "expected a full source commit SHA")
    root = Path(__file__).resolve().parents[3]
    rows, solver = collect(args.proof_dir, root)
    result = write_evidence(args.output_dir, rows, solver, {"source_commit": args.commit, "replay_mode": "fresh"})
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
