"""Regression tests for the paper evidence gate; no actual solver required."""
import hashlib
import json
import tempfile
import unittest
from pathlib import Path

from collect_evidence import LAYERS, collect


class EvidenceGateTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.proof_dir = self.root / "proof-output"
        (self.root / "tools").mkdir()
        for layer in LAYERS:
            (self.root / "tools" / f"parameterized_{layer}.py").write_text("# fixture\n")
            directory = self.proof_dir / layer
            directory.mkdir(parents=True)
            query = directory / "q.smt2"
            query.write_text("(check-sat)\n")
            (directory / "q.stdout").write_text("unsat\n")
            check = {"name": "q", "status": "unsat", "expected": "unsat", "passed": True,
                     "sha256": hashlib.sha256(query.read_bytes()).hexdigest()}
            self.write_report(layer, {"passed": True, "solver": "test", "checks": [check]})

    def read_report(self, layer):
        return json.loads((self.proof_dir / layer / "summary.json").read_text())

    def write_report(self, layer, value):
        (self.proof_dir / layer / "summary.json").write_text(json.dumps(value))

    def test_expected_outcomes(self):
        rows, solver = collect(self.proof_dir, self.root)
        self.assertEqual(sum(row["unsat"] for row in rows), 5)
        self.assertEqual(solver, "test")

    def test_unknown_rejected(self):
        report = self.read_report("progress")
        report["checks"][0]["status"] = "unknown"
        self.write_report("progress", report)
        with self.assertRaises(ValueError):
            collect(self.proof_dir, self.root)

    def test_duplicate_rejected(self):
        report = self.read_report("progress")
        report["checks"].append(report["checks"][0])
        self.write_report("progress", report)
        with self.assertRaises(ValueError):
            collect(self.proof_dir, self.root)

    def test_missing_stdout_rejected(self):
        (self.proof_dir / "line" / "q.stdout").unlink()
        with self.assertRaises(FileNotFoundError):
            collect(self.proof_dir, self.root)

    def test_modified_query_rejected(self):
        (self.proof_dir / "multiline" / "q.smt2").write_text("(assert false)\n(check-sat)\n")
        with self.assertRaises(ValueError):
            collect(self.proof_dir, self.root)

    def test_unreported_query_rejected(self):
        (self.proof_dir / "progress" / "extra.smt2").write_text("(check-sat)\n")
        with self.assertRaises(ValueError):
            collect(self.proof_dir, self.root)


if __name__ == "__main__":
    unittest.main()
