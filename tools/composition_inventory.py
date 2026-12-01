#!/usr/bin/env python3
"""Read-only, conservative evidence inventory for agent proof planning.

Hash compatibility is not formula equivalence, a rerun, or proof transfer.
The output deliberately never reports a new verification result.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "docs/compositional_strategies.json"


def inside(root: Path, relative: str) -> Path:
    path = (root / relative).resolve()
    if not path.is_relative_to(root.resolve()):
        raise ValueError(f"Catalog path escapes repository: {relative}")
    return path


def worktree_changes(root: Path) -> list[str]:
    """Include staged, unstaged and untracked files; never inspect Git history."""
    paths = set()
    for args in (("diff", "--name-only", "-z"),
                 ("diff", "--cached", "--name-only", "-z"),
                 ("ls-files", "--others", "--exclude-standard", "-z")):
        run = subprocess.run(("git", *args), cwd=root, capture_output=True, check=True)
        paths.update(p.decode("utf-8", "surrogateescape") for p in run.stdout.split(b"\0") if p)
    return sorted(paths)


def source_hashes(record: dict) -> dict[str, str]:
    """Read recorded source fingerprints, including nested abstract/concrete runs."""
    sources = {}
    def visit(node):
        if isinstance(node, dict):
            for key, value in node.items():
                if key in ("source_sha256", "model_hashes") and isinstance(value, dict):
                    for name, digest in value.items():
                        if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
                            raise ValueError(f"Invalid source digest: {name}")
                        sources.setdefault(name, set()).add(digest)
                elif key == "sources" and isinstance(value, list):
                    for item in value:
                        if isinstance(item, dict) and isinstance(item.get("file"), str) and isinstance(item.get("sha256"), str):
                            if not re.fullmatch(r"[0-9a-f]{64}", item["sha256"]):
                                raise ValueError(f"Invalid proof source digest: {item['file']}")
                            sources.setdefault(item["file"], set()).add(item["sha256"])
                elif isinstance(value, (dict, list)):
                    visit(value)
        elif isinstance(node, list):
            for value in node:
                visit(value)
    visit(record)
    return {key: sorted(value) for key, value in sources.items()}


def record_passed(record: dict) -> bool | None:
    if type(record.get("passed")) is bool:
        return record["passed"]
    if type(record.get("all_passed")) is bool:
        return record["all_passed"]
    if "abstract_client" in record and "concrete_example" in record:
        values = (record["abstract_client"].get("passed"), record["concrete_example"].get("passed"))
        return all(value is True for value in values) if all(type(v) is bool for v in values) else None
    return None


def inspect_evidence(root: Path, relative: str) -> dict:
    path = inside(root, relative)
    result = {"file": relative, "recorded_pass": None, "source_compatibility": "unavailable",
              "matched": [], "mismatched": [], "missing": [], "unhashed": []}
    if path.suffix != ".json":
        result["source_compatibility"] = "no_machine_readable_manifest"
        return result
    try:
        record = json.loads(path.read_text())
    except (OSError, ValueError) as exc:
        result["error"] = str(exc)
        return result
    if not isinstance(record, dict):
        result["error"] = "Evidence root is not a JSON object"
        return result
    result["recorded_pass"] = record_passed(record)
    sources = source_hashes(record)
    if not sources:
        result["source_compatibility"] = "no_source_hashes"
        return result
    for name, expected in sorted(sources.items()):
        file = inside(root, name)
        if not file.is_file():
            result["missing"].append(name)
        else:
            actual = hashlib.sha256(file.read_bytes()).hexdigest()
            result["matched" if expected == [actual] else "mismatched"].append(name)
    result["source_compatibility"] = ("mismatch" if result["mismatched"] or result["missing"]
                                       else "recorded_sources_match")
    return result


def inventory(root: Path = ROOT, catalog_path: Path | None = None,
              changed_files: list[str] | None = None, selected: set[str] | None = None) -> dict:
    root = root.resolve()
    catalog_path = catalog_path or root / "docs/compositional_strategies.json"
    catalog = json.loads(catalog_path.read_text())
    if catalog.get("format") != "cache-proof-compositional-strategies/v1":
        raise ValueError("Unsupported composition catalog format")
    changed = set(worktree_changes(root) if changed_files is None else changed_files)
    for name in changed:
        inside(root, name)
    strategies = []
    known = set()
    mapped_sources = set()
    for item in catalog["strategies"]:
        identifier = item["id"]
        if identifier in known:
            raise ValueError(f"Duplicate strategy: {identifier}")
        known.add(identifier)
        if selected is not None and identifier not in selected:
            continue
        records = []
        for claim in item["results"]:
            records.extend(inspect_evidence(root, file) for file in claim["evidence"])
        changed_implementation = sorted(set(item["implementation"]) & changed)
        hashed = {name for record in records for name in record["matched"] + record["mismatched"] + record["missing"]}
        mapped_sources.update(hashed | set(item["implementation"]))
        unhashed_implementation = sorted(set(item["implementation"]) - hashed)
        # This is a planning priority, never an authorization to reuse a proof.
        if changed_implementation or any(r["source_compatibility"] == "mismatch" or r["recorded_pass"] is False for r in records):
            action = "fresh_verification_required"
        elif not records or any(r["source_compatibility"] != "recorded_sources_match" or r["recorded_pass"] is not True for r in records) or unhashed_implementation:
            action = "inspect_and_verify"
        else:
            action = "source_compatible_inspect_exact_queries"
        strategies.append({"id": identifier, "kind": item["kind"], "action": action,
                           "changed_implementation": changed_implementation,
                           "unhashed_implementation": unhashed_implementation,
                           "evidence": records, "required_reuse_conditions": item["reuse_conditions"],
                           "verification_commands": item["verification_commands"],
                           "does_not_establish": item["does_not_establish"]})
    if selected and selected - known:
        raise ValueError("Unknown strategies: " + ", ".join(sorted(selected - known)))
    unmapped_code = sorted(name for name in changed - mapped_sources if Path(name).suffix in (".py", ".lean", ".smt2"))
    return {"format": "cache-proof-composition-inventory/v1", "read_only": True,
            "new_proof_established": False, "changed_files": sorted(changed),
            "unmapped_code_changes_for_selected_strategies": unmapped_code,
            "interpretation": "Source hashes are a screening check only. Exact formulas, assumptions, solver settings and fresh gates must still be reviewed; recorded results are not rerun by this command.",
            "strategies": strategies, "open_proof_goals": catalog["open_proof_goals"]}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strategy", action="append", help="Strategy id; repeat to select several")
    parser.add_argument("--changed-file", action="append", help="Override Git worktree scan; repeat as needed")
    parser.add_argument("--output", type=Path, help="Write the JSON inventory to this file as well as stdout")
    args = parser.parse_args()
    result = inventory(changed_files=args.changed_file, selected=set(args.strategy) if args.strategy else None)
    serialized = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(serialized)
    print(serialized, end="")


if __name__ == "__main__":
    main()
