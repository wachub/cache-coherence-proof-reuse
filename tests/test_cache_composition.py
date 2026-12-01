"""Independent conclusions and negative controls for local cache composition."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from cache_composition import (RULE_DECLARATIONS, rule_goal, contract_projection_goals,
                               ack_progress_goals, compose_applications)
from handoff_contracts import ClientContract, HandoffSpec, handoff_clauses, a, neg, eq
from handoff_evidence import Evidence
from fast_verify import solve_goals
from verify_handoff import run


class CacheCompositionTests(unittest.TestCase):
    def test_client_premises_have_satisfiable_operation_witnesses(self):
        client = ClientContract(3)
        goals = {op: a(client.invariant(), client.operation(0, op)) for op in ("read", "store", "cas")}
        result = solve_goals(client.declarations(), goals, cache_dir=None)
        self.assertTrue(all(record["status"] == "sat" for record in result["goals"].values()))

    def test_rule_and_each_missing_premise(self):
        goals = {"sound": rule_goal(), **{key: rule_goal(key) for key in ("projection", "bridge", "client")}}
        result = solve_goals(RULE_DECLARATIONS, goals, cache_dir=None)
        self.assertEqual(result["goals"]["sound"]["status"], "unsat")
        for key in ("projection", "bridge", "client"):
            self.assertEqual(result["goals"][key]["status"], "sat")

    def test_cache_contract_is_sufficient_and_missing_freshness_is_detected(self):
        client = ClientContract(3)
        for variant in ("MESI", "MOESI"):
            model = HandoffSpec(3, 2, variant, "batch_ack")
            goals = contract_projection_goals(client, model)
            self.assertTrue(solve_goals(model.declarations(), goals, cache_dir=None)["passed"])
            clauses = handoff_clauses(model)
            del clauses["current_readable_data"]
            weak = a(*clauses.values(), neg(client.project(model, 0, 0, client.invariant(True))))
            self.assertEqual(solve_goals(model.declarations(), {"weakened": weak}, cache_dir=None)
                             ["goals"]["weakened"]["status"], "sat")

    def test_all_pairs_have_successors_and_descend_but_broken_wait_update_fails(self):
        model = HandoffSpec(3, 2, "MOESI", "batch_ack")
        goals = ack_progress_goals(model)
        self.assertEqual(len(goals), 12)
        self.assertTrue(solve_goals(model.declarations(), goals, cache_dir=None)["passed"])
        steps = model.steps()
        broken = [(label, formula.replace(eq(model.pl(0, "wait", 0, nxt=True), "false"),
                                          eq(model.pl(0, "wait", 0, nxt=True), "true")))
                  if label == "l0::dir:accept_ack_pair_c0_c1" else (label, formula)
                  for label, formula in steps]
        with patch.object(model, "steps", return_value=broken):
            goal = ack_progress_goals(model)["line0_pair0_1_removes_two_waits"]
        self.assertEqual(solve_goals(model.declarations(), {"broken": goal}, cache_dir=None)
                         ["goals"]["broken"]["status"], "sat")

    def test_composed_artifacts_match_independently_checked_conclusions_and_fail_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            report = run(root, 3, (1,), ("MOESI",), False, 15000, "batch_ack")
            self.assertTrue(report["passed"])
            model_record = report["models"][-1]
            self.assertEqual(len(model_record["composition_applications"]), 9)
            model = HandoffSpec(3, 1, "MOESI", "batch_ack")
            goals = {}
            for application in model_record["composition_applications"]:
                artifact = json.loads((root / application["artifact"]).read_text())
                self.assertEqual(application["status"], "derived")
                self.assertEqual(application["solver_calls"], 0)
                self.assertEqual(len(artifact["dependencies"]), 4)
                goals[application["name"]] = artifact["conclusion_violation"]
            # A separate solver call checks the concrete conclusions without assuming
            # the bridge, projection or client lemma conclusions in its query.
            self.assertTrue(solve_goals(model.declarations(), goals, cache_dir=None)["passed"])
            evidence = Evidence(root, 15000)
            proofs = model_record["client_proofs"]
            gates = model_record["gates"]
            rule = report["composition_rule"]
            for broken_gates in ([], [dict(g, status="unknown", passed=False) for g in gates]):
                with self.assertRaises(ValueError):
                    compose_applications(evidence, ClientContract(3), model, "bad", rule, proofs, broken_gates)
            for missing in ("initial", "induction", "client_contract_projection", "client_step_bridge_cas_core2"):
                trimmed = [g for g in gates if g["name"].rsplit("/", 1)[-1] != missing]
                with self.subTest(missing=missing), self.assertRaises(ValueError):
                    compose_applications(evidence, ClientContract(3), model, "bad", rule, proofs, trimmed)
            with self.assertRaises(ValueError):
                compose_applications(evidence, ClientContract(3), model, "bad", rule, proofs, gates + [gates[0]])
            with self.assertRaises(ValueError):
                compose_applications(evidence, ClientContract(3), model, "bad", rule, proofs + [proofs[0]], gates)
            # Even a correctly hashed and genuinely UNSAT query is not the required
            # induction premise if it proves only 'false' rather than the backend.
            fake = evidence.check("unrelated/induction", "", "false")
            replaced = [fake if g["name"].endswith("/full/induction") else g for g in gates]
            with self.assertRaises(ValueError):
                compose_applications(evidence, ClientContract(3), model, "bad", rule, proofs, replaced)
            # A successful-looking record cannot survive changed query artifacts.
            (root / proofs[0]["query"]).write_text("corrupted")
            with self.assertRaises(ValueError):
                compose_applications(evidence, ClientContract(3), model, "bad", rule, proofs, gates)


if __name__ == "__main__":
    unittest.main()
