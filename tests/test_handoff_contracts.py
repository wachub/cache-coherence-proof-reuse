"""Soundness boundaries of the handoff audit, evidence and reuse prototype."""
from pathlib import Path
import json
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from handoff_contracts import ClientContract, HandoffSpec, handoff_clauses, transition_diff, a, neg
from handoff_evidence import Evidence, macro_goals, read_values, find_trace, seeds
from verify_handoff import audit, full_goals, run
from fast_verify import solve_goals
from z3_output import single_check_sat_status


class HandoffContractTests(unittest.TestCase):
    def test_impossible_backend_initialization_cannot_pass_vacuously(self):
        model = HandoffSpec(3, 1, "MESI", "baseline")
        with tempfile.TemporaryDirectory() as tmp, patch.object(model, "init", return_value="false"), \
                patch("verify_handoff.HandoffSpec", return_value=model):
            with self.assertRaises(RuntimeError):
                run(tmp, 3, (1,), ("MESI",), False, 15000, "baseline")
            self.assertFalse(json.loads((Path(tmp) / "summary.json").read_text())["passed"])
    def test_component_choice_keeps_all_client_operations_and_fresh_gates(self):
        for candidate in ("baseline", "batch_ack"):
            with self.subTest(candidate=candidate), tempfile.TemporaryDirectory() as tmp:
                report = run(Path(tmp), 3, (1,), ("MESI", "MOESI"), False, 15000, candidate)
                self.assertTrue(report["passed"])
                self.assertEqual(report["client_operations"], ["read", "store", "cas"])
                self.assertEqual(report["client_lemmas_initially_solved"], 9)
                expected_edits = {"baseline"} if candidate == "baseline" else {"baseline", "batch_ack"}
                self.assertEqual({model["edit"] for model in report["models"]}, expected_edits)
                for model in report["models"]:
                    self.assertTrue(model["fresh_gates_passed"])
                    names = {gate["name"].rsplit("/", 1)[-1] for gate in model["gates"]}
                    for op in ("read", "store", "cas"):
                        for c in range(3):
                            self.assertIn(f"client_step_bridge_{op}_core{c}", names)
                self.assertEqual(report["client_lemmas_reused"], 9 if candidate == "baseline" else 27)

    def test_single_solver_status_rejects_malformed_output(self):
        for status in ("sat", "unsat", "unknown"):
            self.assertEqual(single_check_sat_status("\n" + status + "\n"), status)
        for raw in ('unsat\n(error "bad query")', "unsat\nsat", "", "success\nunsat"):
            with self.subTest(raw=raw), self.assertRaises(RuntimeError):
                single_check_sat_status(raw)

    def test_client_lemmas_and_backend_bridges(self):
        client = ClientContract(3)
        result = solve_goals(client.declarations(), client.goals(), cache_dir=None)
        self.assertTrue(result["passed"], result)
        for variant in ("MESI", "MOESI"):
            with self.subTest(variant=variant):
                model = HandoffSpec(3, 1, variant, "batch_ack")
                goals = full_goals(model) | client.bridge_goals(model)
                goals.update({"audit_" + key: a(model.inv(), model.T(), neg(value))
                              for key, value in handoff_clauses(model).items()})
                result = solve_goals(model.declarations(), goals, cache_dir=None, timeout_ms=10000)
                self.assertTrue(result["passed"], result)

    def test_pair_macro_checks_every_line_and_pair(self):
        before = HandoffSpec(3, 2)
        after = HandoffSpec(3, 2, edit="batch_ack")
        goals = macro_goals(before, after)
        self.assertEqual(len(goals), 6)
        result = solve_goals(after.declarations(), goals, cache_dir=None)
        self.assertTrue(result["passed"], result)
        delta = transition_diff(before, after)
        self.assertEqual(len(delta["added"]), 6)
        self.assertEqual(delta["changed"], [])
        self.assertNotEqual(before.T(), after.T())

    def test_mutants_break_expected_assumptions_without_assuming_post_invariant(self):
        expected = {"early_ack": "ack_revokes_permission", "early_grant": "exclusive_reservation",
                    "early_release": "release_drains_messages", "drop_dirty": "latest_data_preserved"}
        for edit, clause in expected.items():
            with self.subTest(edit=edit):
                model = HandoffSpec(3, 1, "MOESI", edit)
                goal = a(model.inv(), model.T(), neg(handoff_clauses(model)[clause]))
                result = solve_goals(model.declarations(), {clause: goal}, cache_dir=None)
                self.assertEqual(result["goals"][clause]["status"], "sat")

    def test_counterexample_reachable_and_replayed(self):
        model = HandoffSpec(3, 1, edit="early_ack")
        changed = transition_diff(HandoffSpec(3, 1), model)["changed"]
        with tempfile.TemporaryDirectory() as td:
            result = find_trace(model, Evidence(td), "trace", seeds("early_ack"),
                                neg(handoff_clauses(model)["ack_revokes_permission"]),
                                transition_target=True, changed_labels=changed, max_suffix=1)
            self.assertTrue(result["reachable"])
            self.assertEqual(result["replay"]["status"], "sat")
            final = result["states"][-1]
            self.assertTrue(any(final[f"l0__ack_{c}"] and final[f"l0__mode_{c}"] == 1 for c in range(3)))
            self.assertTrue((Path(td) / "trace/replay.smt2").exists())

    def test_missing_or_failed_producer_gate_forbids_reuse(self):
        with tempfile.TemporaryDirectory() as td:
            evidence = Evidence(td)
            proof = evidence.check("client", "", "false")
            for gates in ([], [dict(proof, status="sat", passed=False)],
                          [dict(proof, status="unknown", passed=False)]):
                with self.subTest(gates=gates), self.assertRaises(ValueError):
                    evidence.reuse("reuse", "", "false", proof, gates)

    def test_reuse_invalidated_by_formula_settings_or_artifact_changes(self):
        with tempfile.TemporaryDirectory() as td:
            evidence = Evidence(td)
            proof = evidence.check("client", "", "false")
            reused = evidence.reuse("reuse", "", "false", proof, [proof])
            self.assertEqual(reused["solver_calls"], 0)
            with self.assertRaises(ValueError):
                evidence.reuse("changed", "", "true", proof, [proof])
            with self.assertRaises(ValueError):
                evidence.reuse("version", "", "false", dict(proof, solver_version="other"), [proof])
            evidence.seed += 1
            with self.assertRaises(ValueError):
                evidence.reuse("seed", "", "false", proof, [proof])
            evidence.seed -= 1
            (Path(td) / proof["query"]).write_text("corrupted")
            with self.assertRaises(ValueError):
                evidence.reuse("corrupt", "", "false", proof, [proof])

    def test_contract_changes_require_reference_revalidation(self):
        with tempfile.TemporaryDirectory() as td:
            model = HandoffSpec(3, 1)
            with self.assertRaises(ValueError):
                audit(model, model, Evidence(td), "changed", reference={
                    "vocabulary_sha256": "wrong", "compatible": True})

    def test_strict_model_output_rejects_errors_missing_and_duplicate_values(self):
        self.assertEqual(read_values("sat\n((x (- 1)) (y true))", {"x": None, "y": None}), {"x": -1, "y": True})
        for raw in ('sat\n(error "oops")\n((x 1))', "sat\n((x 1) (x 2))", "sat",
                    "sat\n((z 1))", "unknown\n((x 1))", "sat\n((x 1)", "sat\n((x bogus))"):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                read_values(raw, {"x": None})

    def test_unknown_edit_fails_closed(self):
        with self.assertRaises(ValueError):
            HandoffSpec(3, 1, edit="unclassified")


if __name__ == "__main__":
    unittest.main()
