"""Atomic run state prevents stale successful summaries after failed reruns."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import tempfile


def atomic_json(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    name = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent,
                                         prefix=".proof-run-", suffix=".tmp", delete=False) as file:
            name = file.name
            json.dump(data, file, indent=2)
            file.write("\n")
        os.replace(name, path)
    finally:
        if name and Path(name).exists():
            Path(name).unlink()


@contextmanager
def tracked_report(output):
    path = Path(output) / "summary.json"
    atomic_json(path, {"passed": None, "state": "running"})
    finished = False
    def finish(report):
        nonlocal finished
        atomic_json(path, dict(report, state="completed" if report.get("passed") is True else "failed"))
        finished = True
    try:
        yield finish
        if not finished:
            raise RuntimeError("Proof run did not supply a final report")
    except BaseException as exc:
        atomic_json(path, {"passed": False, "state": "cancelled" if isinstance(exc, KeyboardInterrupt) else "failed",
                           "error": f"{type(exc).__name__}: {exc}"})
        raise
