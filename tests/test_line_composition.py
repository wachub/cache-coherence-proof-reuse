"""Symbolic line indices must not be replaced by a finite line sweep."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from line_composition import SymbolicLineClient, verify_symbolic_lines
from handoff_evidence import Evidence
from handoff_contracts import a, eq, neg
from fast_verify import solve_goals


class SymbolicLineCompositionTests(unittest.TestCase):
    def test_cas_success_failure_and_equal_payload_versions(self):
        model = SymbolicLineClient(3)
        pre = a(model.bounds(), model.invariant("active"), model.transition(0, "cas"))
        data = "(select (select payload active) (select latest active))"
        success = a(pre, eq(data, "expected"))
        failure = a(pre, neg(eq(data, "expected")))
        cases = {
            "success_reachable": success, "failure_reachable": failure,
            "success_updates": a(success, neg(eq("(select latest_next active)", "(+ (select latest active) 1)"))),
            "failure_preserves": a(failure, neg(a(eq("latest_next", "latest"), eq("payload_next", "payload")))),
            # Distinct ghost versions may have the same data; CAS compares data.
            "aba_success": a(success, eq("(select latest active)", "2"), eq("expected", "7"),
                             eq("(select (select payload active) 1)", "7")),
        }
        result = solve_goals(model.declarations(), cases, cache_dir=None)
        for name in ("success_reachable", "failure_reachable", "aba_success"):
            self.assertEqual(result["goals"][name]["status"], "sat")
        for name in ("success_updates", "failure_preserves"):
            self.assertEqual(result["goals"][name]["status"], "unsat")
    def test_all_line_obligations_witnesses_and_mutant(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = verify_symbolic_lines(Evidence(tmp, 15000), 4)
            self.assertTrue(result["passed"])
            self.assertEqual(len(result["checks"]), 51)
            self.assertTrue(all(r["status"] == "unsat" for r in result["checks"]))
            self.assertTrue(all(r["status"] == "sat" for r in result["witnesses"]))
            self.assertEqual(result["negative_control"]["status"], "sat")
            script = (Path(tmp) / result["checks"][1]["query"]).read_text()
            self.assertIn("(declare-const N Int)", script)
            self.assertIn("(declare-const observer Int)", script)
            self.assertNotIn("(= N 3)", script)

    def test_distinct_lines_and_equal_lines_have_successful_witnesses(self):
        model = SymbolicLineClient(3)
        base = model.witnesses()["store"]
        result = solve_goals(model.declarations(), {
            "same": a(base, eq("active", "observer")),
            "far_apart": a(base, eq("N", "1000001"), eq("active", "0"), eq("observer", "1000000")),
        }, cache_dir=None)
        self.assertTrue(all(record["status"] == "sat" for record in result["goals"].values()))

    def test_broken_cross_line_write_is_detected_at_unbounded_indices(self):
        model = SymbolicLineClient(3)
        goal = a(model.negative_control(), eq("N", "1000001"), eq("active", "0"), eq("observer", "1000000"))
        result = solve_goals(model.declarations(), {"broken": goal}, cache_dir=None)
        self.assertEqual(result["goals"]["broken"]["status"], "sat")


if __name__ == "__main__":
    unittest.main()
