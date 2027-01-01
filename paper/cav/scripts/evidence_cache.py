"""Content-addressed, fail-closed reuse of the core paper replay.

This is a build cache, not proof transfer between changed models. Only the
identical source/solver/environment may reuse a successful replay. Raw solver
outputs are revalidated, and the original proof commit is never relabelled.
"""
import argparse
import ctypes
import hashlib
import json
import os
import platform
import re
import subprocess
from datetime import datetime, timezone
from pathlib import Path

from collect_evidence import collect, require, write_evidence

ROOT = Path(__file__).resolve().parents[3]
MANIFEST = "replay-manifest.json"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def file_hashes(root, paths):
    return {p.relative_to(root).as_posix(): digest(p) for p in sorted(paths)}


def proof_inputs(root=ROOT):
    files = list((root / "tools").glob("parameterized_*.py"))
    require(bool(files), "No parameterized proof sources")
    files += [root / "paper/cav/scripts" / name for name in
              ("collect_evidence.py", "evidence_cache.py", "run_evidence.sh")]
    files += [root / ".github/workflows/cav-paper.yml"]
    return file_hashes(root, files)


def solver_identity():
    lib = ctypes.CDLL("libz3.so.4")
    lib.Z3_get_full_version.restype = ctypes.c_char_p
    # Fingerprint the actual loaded shared object, not just the package name.
    paths = set()
    for line in Path("/proc/self/maps").read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and "/libz3.so" in fields[5]:
            paths.add(Path(fields[5]).resolve())
    require(len(paths) == 1, "Unable to identify the loaded Z3 shared library")
    return {"version": lib.Z3_get_full_version().decode(),
            "sha256": digest(paths.pop())}


def fingerprint(root=ROOT):
    return {"schema": 1, "sources": proof_inputs(root),
            "solver": solver_identity(), "python": platform.python_version(),
            "machine": platform.machine(), "system": platform.system(),
            "timeout_ms_per_query": 30000}


def cache_key(inputs):
    return hashlib.sha256(canonical(inputs)).hexdigest()


def inventory(proof_dir):
    files = [p for p in proof_dir.rglob("*") if p.is_file()
             and p != proof_dir / MANIFEST]
    require(bool(files), "No raw proof output")
    return file_hashes(proof_dir, files)


def validate_commit(commit):
    require(bool(re.fullmatch(r"[0-9a-f]{40}", commit)),
            "Expected full source commit SHA")


def seal(proof_dir, inputs, commit, run_url):
    validate_commit(commit)
    manifest = {"key": cache_key(inputs), "inputs": inputs,
                "source_commit": commit, "source_run_url": run_url,
                "proved_at_utc": datetime.now(timezone.utc).isoformat(),
                "files": inventory(proof_dir)}
    (proof_dir / MANIFEST).write_text(json.dumps(manifest, indent=2) + "\n")
    return manifest


def validate(proof_dir, inputs):
    manifest = json.loads((proof_dir / MANIFEST).read_text())
    require(manifest["inputs"] == inputs and manifest["key"] == cache_key(inputs),
            "Proof cache inputs differ from the current checkout/runtime")
    require(manifest["files"] == inventory(proof_dir),
            "Proof cache raw-file inventory or hash mismatch")
    validate_commit(manifest["source_commit"])
    return manifest


def render(proof_dir, output_dir, inputs, commit, mode, root=ROOT):
    validate_commit(commit)
    manifest = validate(proof_dir, inputs)
    rows, solver = collect(proof_dir, root)
    require(solver == inputs["solver"]["version"], "Replay solver/runtime mismatch")
    if mode == "fresh":
        require(manifest["source_commit"] == commit, "Fresh replay commit mismatch")
    metadata = {"source_commit": manifest["source_commit"],
                "render_commit": commit,
                "replay_mode": mode,
                "source_run_url": manifest["source_run_url"],
                "proved_at_utc": manifest["proved_at_utc"],
                "cache_key": manifest["key"],
                "input_fingerprint": inputs}
    return write_evidence(output_dir, rows, solver, metadata)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("key", "fresh", "reuse"))
    parser.add_argument("--proof-dir", type=Path, default=ROOT / "proof-output/cav")
    parser.add_argument("--output-dir", type=Path, default=ROOT / "paper/cav/generated")
    parser.add_argument("--commit", default=None)
    args = parser.parse_args()
    inputs = fingerprint()
    if args.command == "key":
        print(cache_key(inputs))
        return
    commit = args.commit or subprocess.check_output(
        ["git", "-C", str(ROOT), "rev-parse", "HEAD"], text=True).strip()
    if args.command == "fresh":
        # Validate before trusting or sealing any successful proof output.
        rows, solver = collect(args.proof_dir, ROOT)
        require(solver == inputs["solver"]["version"], "Replay solver/runtime mismatch")
        server = os.getenv("GITHUB_SERVER_URL", "")
        repo = os.getenv("GITHUB_REPOSITORY", "")
        run_id = os.getenv("GITHUB_RUN_ID", "")
        run_url = f"{server}/{repo}/actions/runs/{run_id}" if server and repo and run_id else None
        seal(args.proof_dir, inputs, commit, run_url)
    result = render(args.proof_dir, args.output_dir, inputs, commit, args.command)
    print(json.dumps({k: result[k] for k in ("source_commit", "render_commit", "replay_mode", "solver", "total")}, indent=2))


if __name__ == "__main__":
    main()
