"""Temporal proof checks, concrete premises, and deliberately invalid controls."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from starvation_verify import (PROOF_THEOREMS, StarvationSpec, check_temporal_kernel,
                               explicit_successor, premises, run)
from handoff_contracts import HandoffSpec
from fast_verify import solve_goals
from verify_handoff import full_goals

LEAN = os.environ.get("LEAN_BIN") or shutil.which("lean")


class StarvationPremiseTests(unittest.TestCase):
    def test_all_backends_induction_and_temporal_premises_are_fresh(self):
        for variant in ("MESI", "MOESI"):
            for candidate in ("baseline", "batch_ack"):
                with self.subTest(variant=variant, candidate=candidate):
                    model = StarvationSpec(2, 1, variant, candidate)
                    old = HandoffSpec(2, 1, variant, candidate)
                    self.assertEqual(model.init(), old.init())
                    self.assertEqual(model.declarations(), old.declarations())
                    self.assertEqual(model.T(), old.T())
                    self.assertNotEqual(model.inv(), old.inv())
                    result = solve_goals(model.declarations(), full_goals(model) | premises(model),
                                         timeout_ms=15000, cache_dir=None)
                    failures = {k: v["status"] for k, v in result["goals"].items() if v["status"] != "unsat"}
                    self.assertFalse(failures, failures)

    def test_old_invariant_and_unfair_arbiter_fail_the_relevant_premises(self):
        old = HandoffSpec(3, 1, "MOESI", "batch_ack")
        unfair = StarvationSpec(3, 1, "MOESI", "batch_ack")
        unfair.unfair_arbiter = True
        cases = {"old": premises(old)["line0_core0_grant_enables_completion"],
                 "unfair": premises(unfair)["line0_core0_pending_rank_nonincreasing"]}
        result = solve_goals(old.declarations(), cases, cache_dir=None)
        self.assertTrue(all(v["status"] == "sat" for v in result["goals"].values()))

    def test_successor_extraction_rejects_missing_cyclic_or_conflicting_frames(self):
        class Tiny:
            keys = ("x", "y")
            def v(self, key, nxt=False):
                return key + ("_next" if nxt else "")
        model = Tiny()
        self.assertEqual(explicit_successor(model, "(and (= x_next (+ x 1)) (= y_next y))"),
                         {"x_next": "(+ x 1)", "y_next": "y"})
        for step in ("(= x_next x)", "(and (= x_next y_next) (= y_next y))",
                     "(and (= x_next x) (= x_next 2) (= y_next y))",
                     "(or (= x_next x) (= y_next y))"):
            with self.subTest(step=step), self.assertRaises(ValueError):
                explicit_successor(model, step)

    def test_identity_and_actual_successor_gates_are_not_omitted(self):
        model = StarvationSpec(3, 2, "MOESI", "batch_ack")
        goals = premises(model)
        for core in range(3):
            self.assertIn(f"core{core}_busy_epoch_preserves_command", goals)
            self.assertIn(f"core{core}_busy_excludes_reissue", goals)
            for line in range(2):
                self.assertIn(f"line{line}_core{core}_pending_persists_until_grant", goals)
        self.assertTrue(any("accept_ack_pair" in name and name.endswith("guard_has_actual_successor") for name in goals))
        self.assertTrue(any("complete_cas" in name and name.endswith("actual_step_has_guard") for name in goals))

    def test_invalid_settings_fail_and_invalidate_old_success(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "summary.json"
            path.write_text('{"passed":true,"state":"completed"}')
            with self.assertRaises(ValueError):
                run(tmp, timeout_ms=0)
            record = json.loads(path.read_text())
            self.assertFalse(record["passed"])
            self.assertEqual(record["state"], "failed")


class TemporalKernelTests(unittest.TestCase):
    def test_missing_lean_never_turns_smt_results_into_a_temporal_proof(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, {}, clear=True), patch("starvation_verify.shutil.which", return_value=None):
            with self.assertRaisesRegex(RuntimeError, "Lean is required"):
                check_temporal_kernel(tmp)

    def test_failed_compilation_and_untrusted_axioms_are_rejected(self):
        version = subprocess.CompletedProcess([], 0, "Lean test", "")
        bad_axioms = "\n".join(f"'CacheStarvation.{n}' depends on axioms: [sorryAx]" for n in PROOF_THEOREMS["Starvation.lean"])
        for result in (subprocess.CompletedProcess([], 1, "compile failure", ""),
                       subprocess.CompletedProcess([], 0, bad_axioms, ""),
                       subprocess.CompletedProcess([], 0, "", "")):
            with self.subTest(result=result), tempfile.TemporaryDirectory() as tmp:
                with patch("starvation_verify.subprocess.run", side_effect=[version, result]):
                    with self.assertRaises(RuntimeError):
                        check_temporal_kernel(tmp, "fake-lean")

    @unittest.skipUnless(LEAN, "Set LEAN_BIN to run the independent temporal kernel checks")
    def test_temporal_theorems_adapter_identity_and_fairness_controls_compile(self):
        with tempfile.TemporaryDirectory() as tmp:
            record = check_temporal_kernel(tmp, LEAN)
            self.assertTrue(record["passed"])
            self.assertEqual(len(record["sources"]), 3)
            self.assertTrue(all(set(r["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for r in record["sources"]))

    @unittest.skipUnless(LEAN, "Set LEAN_BIN to run the temporal/concrete integration test")
    def test_complete_run_has_real_read_store_and_both_cas_witnesses(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = run(tmp, 2, (1,), ("MOESI",), ("batch_ack",), lean=LEAN)
            self.assertTrue(result["passed"])
            model = result["models"][0]
            self.assertEqual({w["operation"] for w in model["witnesses"]}, {"read", "store", "cas_success", "cas_failure"})
            self.assertTrue(all(w["replay"]["status"] == "sat" for w in model["witnesses"]))
            self.assertTrue(all(c["status"] == "sat" and c["passed"] for c in model["negative_controls"]))
            self.assertEqual(json.loads((Path(tmp) / "summary.json").read_text())["state"], "completed")


if __name__ == "__main__":
    unittest.main()
