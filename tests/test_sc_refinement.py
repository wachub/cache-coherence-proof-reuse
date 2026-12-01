"""SC simulation must cover protocol steps, cross-line frames and call order."""
import os
import subprocess
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from sc_refinement import OrdinarySpec, WrongRead, simulation_goals, check_kernel, run
from handoff_contracts import HandoffSpec
from fast_verify import solve_goals

LEAN = os.environ.get("LEAN_BIN") or shutil.which("lean")


class SCSimulationTests(unittest.TestCase):
    def test_ordinary_view_is_exact_and_has_no_speculative_actions(self):
        for variant in ("MESI", "MOESI"):
            for edit in ("baseline", "batch_ack"):
                model = OrdinarySpec(2, 2, variant, edit)
                full = HandoffSpec(2, 2, variant, edit)
                self.assertEqual(model.init(), full.init())
                self.assertEqual(dict(model.steps()), {n: s for n, s in full.steps() if n not in dict(full.delta_steps())})
                self.assertTrue(set(dict(model.steps())).isdisjoint(dict(full.delta_steps())))
                solved = solve_goals(model.declarations(), simulation_goals(model), timeout_ms=15000, cache_dir=None)
                failed = {n: r["status"] for n, r in solved["goals"].items() if r["status"] != "unsat"}
                self.assertFalse(failed, (variant, edit, failed))

    def test_wrong_read_cross_line_corruption_and_busy_reissue_are_rejected(self):
        class CorruptOtherLine(OrdinarySpec):
            def step(self, label, guard, patch):
                if label == "core0:ask_read_line0":
                    patch = dict(patch, payload_1="(store payload_1 l1__latest (+ (select payload_1 l1__latest) 1))")
                return super().step(label, guard, patch)
        class ReissueWhileBusy(OrdinarySpec):
            def step(self, label, guard, patch):
                if label == "core0:issue_2_line1":
                    guard = "true"
                return super().step(label, guard, patch)
        for cls, label in ((WrongRead, "core0:complete_read_line0"),
                           (CorruptOtherLine, "core0:ask_read_line0"),
                           (ReissueWhileBusy, "core0:issue_2_line1")):
            model = cls(2, 2, "MOESI", "baseline")
            index = [n for n, _ in model.steps()].index(label)
            query = simulation_goals(model)[f"step_{index}_simulation"]
            result = solve_goals(model.declarations(), {"broken": query}, cache_dir=None)
            self.assertEqual(result["goals"]["broken"]["status"], "sat", cls.__name__)

    def test_kernel_is_required(self):
        with patch.dict(os.environ, {}, clear=True), patch("sc_refinement.shutil.which", return_value=None):
            with self.assertRaisesRegex(RuntimeError, "Lean is required"):
                check_kernel("/tmp")

    def test_missing_or_unfinished_kernel_output_never_passes(self):
        version = subprocess.CompletedProcess([], 0, "Lean test", "")
        for result in (subprocess.CompletedProcess([], 1, "proof error", ""),
                       subprocess.CompletedProcess([], 0, "'CacheSC.run_has_sequential_memory_history' depends on axioms: [sorryAx]", ""),
                       subprocess.CompletedProcess([], 0, "", "")):
            with tempfile.TemporaryDirectory() as tmp, patch("sc_refinement.subprocess.run", side_effect=[version, result]):
                with self.assertRaises(RuntimeError):
                    check_kernel(tmp, "fake-lean")

    @unittest.skipUnless(LEAN, "Set LEAN_BIN for SC kernel/integration checks")
    def test_kernel_plus_initialized_cross_line_publication_and_wrong_read(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = run(tmp, 2, (2,), ("MESI", "MOESI"), ("batch_ack",), lean=LEAN)
            self.assertTrue(result["passed"])
            self.assertFalse(result["fairness_required"])
            self.assertIn("concrete_trace_has_sc_history", result["kernel_theorem"]["theorems"])
            for model in result["models"]:
                self.assertTrue(model["ordinary_step_formulas_unchanged"])
                self.assertEqual([c["status"] for c in model["publication_sanity"]], ["sat", "unsat"])
                self.assertEqual({w["operation"] for w in model["positive_witnesses"]}, {"read", "store", "cas_success", "cas_failure"})
                self.assertTrue(model["reachable_negative_controls"][0]["reachable"])
                self.assertEqual(model["reachable_negative_controls"][0]["replay"]["status"], "sat")


if __name__ == "__main__":
    unittest.main()
