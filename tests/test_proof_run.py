"""Failed reruns must not expose old successful proof reports."""
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from proof_run import tracked_report
from verify_mesi_moesi_v20 import emit
from verify_handoff import run


class ProofRunTests(unittest.TestCase):
    def test_failure_and_interruption_replace_stale_success(self):
        for error, state in ((RuntimeError("solver unavailable"), "failed"), (KeyboardInterrupt(), "cancelled")):
            with tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "summary.json"
                path.write_text('{"passed": true}')
                with self.assertRaises(type(error)):
                    with tracked_report(tmp):
                        current = json.loads(path.read_text())
                        self.assertIsNone(current["passed"])
                        self.assertEqual(current["state"], "running")
                        raise error
                self.assertFalse(json.loads(path.read_text())["passed"])
                self.assertEqual(json.loads(path.read_text())["state"], state)

    def test_final_report_required_and_successful_completion_preserves_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(RuntimeError):
                with tracked_report(tmp):
                    pass
            with tracked_report(tmp) as finish:
                finish({"passed": True, "solver_version": "test", "checks": ["evidence"]})
            report = json.loads((Path(tmp) / "summary.json").read_text())
            self.assertEqual(report["state"], "completed")
            self.assertEqual(report["checks"], ["evidence"])
            self.assertFalse(list(Path(tmp).glob(".proof-run-*.tmp")))

    def test_handoff_startup_failure_cannot_leave_previous_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "summary.json"
            path.write_text('{"passed": true}')
            with patch("verify_handoff.Evidence", side_effect=RuntimeError("missing Z3")):
                with self.assertRaises(RuntimeError):
                    run(tmp, 3, (1,), ("MESI",), False)
            self.assertFalse(json.loads(path.read_text())["passed"])

    def test_legacy_runner_rejects_extra_solver_errors_and_unknown_is_not_proof(self):
        model = SimpleNamespace(declarations=lambda: "")
        with tempfile.TemporaryDirectory() as tmp:
            for output in ('unsat\n(error "parser failure")\n', "unsat\nunsupported\n", "", "unsat\nsat\n"):
                with self.subTest(output=output), patch("verify_mesi_moesi_v20.z3_smt", return_value=output):
                    with self.assertRaises(RuntimeError):
                        emit(model, Path(tmp), "bad", "false")
            with patch("verify_mesi_moesi_v20.z3_smt", return_value="unknown\n"):
                self.assertFalse(emit(model, Path(tmp), "unknown", "false")["passed"])


if __name__ == "__main__":
    unittest.main()
