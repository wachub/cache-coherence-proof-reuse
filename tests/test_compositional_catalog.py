"""The agent-facing catalog must remain tied to real proof records and scope."""
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "docs/compositional_strategies.json"


class CompositionalCatalogTests(unittest.TestCase):
    def test_catalog_references_and_claims_match_recorded_evidence(self):
        catalog = json.loads(CATALOG.read_text())
        self.assertEqual(catalog["format"], "cache-proof-compositional-strategies/v1")
        strategies = {row["id"]: row for row in catalog["strategies"]}
        self.assertEqual(len(strategies), len(catalog["strategies"]))
        self.assertEqual(set(strategies), {
            "typed_transition_family_contracts", "template_guided_effect_inference",
            "handoff_guarantee_audit_and_client_reuse", "local_client_safety_composition_rule",
            "local_pair_ack_progress_obligations", "symbolic_line_client_composition",
            "conditional_temporal_state_machine_lifting", "ordinary_sc_forward_simulation"})
        for item in strategies.values():
            self.assertTrue(item["reuse_conditions"])
            self.assertTrue(item["does_not_establish"])
            self.assertTrue(item["results"])
            self.assertTrue(item["verification_commands"])
            for relpath in item["implementation"] + item["documentation"] + [
                    evidence for result in item["results"] for evidence in result["evidence"]]:
                path = ROOT / relpath
                self.assertTrue(path.is_file(), (item["id"], relpath))
                if path.suffix == ".json":
                    json.loads(path.read_text())

        inferred = strategies["template_guided_effect_inference"]
        self.assertEqual(len(inferred["effect_vocabulary"]), 4)
        for lines in (2, 3):
            record = json.loads((ROOT / f"docs/results/auto_contracts_4cores_{lines}lines.json").read_text())
            self.assertTrue(record["all_passed"])
            self.assertEqual(len(record["families"]), 7)

        local = json.loads((ROOT / "docs/results/cache_composition_rule.json").read_text())
        self.assertTrue(local["passed"])
        self.assertEqual(local["client_lemmas_reused"], 84)
        self.assertEqual(local["derived_conclusions"], 240)
        self.assertEqual(local["contract_supply_checks"], 20)
        self.assertEqual(local["pair_progress_checks"], 120)
        abstract = json.loads((ROOT / "docs/results/arbitrary_line_composition.json").read_text())
        self.assertTrue(abstract["abstract_client"]["passed"])
        self.assertEqual(len(abstract["abstract_client"]["symbolic_lines"]["checks"]), 51)
        temporal = json.loads((ROOT / "docs/results/starvation_freedom.json").read_text())
        self.assertTrue(temporal["temporal_theorem"]["passed"])
        self.assertEqual((temporal["checks_unsat"], temporal["negative_controls_sat"],
                          temporal["reachable_completion_traces"]), (4444, 16, 32))
        self.assertIn("not_automatic_safety_reuse", strategies["conditional_temporal_state_machine_lifting"]["kind"])
        self.assertEqual({goal["id"] for goal in catalog["open_proof_goals"]}, {
            "full_sc_trace_refinement", "all_size_concrete_backend",
            "speculative_preissue_progress", "independently_checked_smt_certificates"})
        self.assertTrue(all(goal["status"] == "unproved" for goal in catalog["open_proof_goals"]))


if __name__ == "__main__":
    unittest.main()
