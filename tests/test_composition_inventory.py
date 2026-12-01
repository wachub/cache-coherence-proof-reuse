"""Conservative planning must never promote source hashes to a fresh proof."""
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from composition_inventory import inventory, inspect_evidence, source_hashes


class CompositionInventoryTests(unittest.TestCase):
    def test_current_catalog_is_actionable_and_never_claims_new_proof(self):
        report = inventory(ROOT, changed_files=[])
        self.assertFalse(report["new_proof_established"])
        self.assertEqual(len(report["strategies"]), 8)
        for item in report["strategies"]:
            self.assertTrue(item["verification_commands"])
            self.assertTrue(item["required_reuse_conditions"])
            self.assertTrue(item["does_not_establish"])
            self.assertTrue(item["evidence"])
        self.assertEqual(report["open_proof_goals"][0]["status"], "unproved")

    def test_matching_hash_is_only_a_candidate_then_change_requires_fresh_run(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "docs").mkdir()
            (root / "tools").mkdir()
            (root / "tools/model.py").write_text("original")
            digest = hashlib.sha256(b"original").hexdigest()
            (root / "docs/result.json").write_text(json.dumps({"passed": True, "source_sha256": {"tools/model.py": digest}}))
            catalog = {"format": "cache-proof-compositional-strategies/v1", "open_proof_goals": [],
                       "strategies": [{"id": "s", "kind": "local", "results": [{"evidence": ["docs/result.json"]}],
                                       "implementation": ["tools/model.py"], "reuse_conditions": ["exact query"],
                                       "verification_commands": ["python tools/model.py"], "does_not_establish": ["SC"]}]}
            (root / "docs/compositional_strategies.json").write_text(json.dumps(catalog))
            first = inventory(root, changed_files=[])["strategies"][0]
            self.assertEqual(first["action"], "source_compatible_inspect_exact_queries")
            self.assertFalse(inventory(root, changed_files=[])["new_proof_established"])
            second = inventory(root, changed_files=["tools/model.py"])["strategies"][0]
            self.assertEqual(second["action"], "fresh_verification_required")
            (root / "tools/model.py").write_text("changed")
            third = inventory(root, changed_files=[])["strategies"][0]
            self.assertEqual(third["action"], "fresh_verification_required")
            self.assertEqual(third["evidence"][0]["mismatched"], ["tools/model.py"])

    def test_missing_or_unhashed_provenance_requires_inspection(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "docs").mkdir()
            (root / "docs/result.json").write_text('{"passed":true}')
            record = inspect_evidence(root, "docs/result.json")
            self.assertEqual(record["source_compatibility"], "no_source_hashes")
            self.assertEqual(record["recorded_pass"], True)
            self.assertEqual(inspect_evidence(root, "docs/missing.json")["source_compatibility"], "unavailable")
            self.assertEqual(inspect_evidence(root, "docs/narrative.md")["source_compatibility"], "no_machine_readable_manifest")

    def test_recursive_source_hashes_and_path_escape_fail_closed(self):
        digest = "a" * 64
        record = {"abstract_client": {"source_sha256": {"a.py": digest}},
                  "temporal_theorem": {"sources": [{"file": "proofs/P.lean", "sha256": digest}]}}
        self.assertEqual(source_hashes(record), {"a.py": [digest], "proofs/P.lean": [digest]})
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(ValueError):
                inspect_evidence(Path(tmp), "../outside.json")
        with self.assertRaises(ValueError):
            source_hashes({"source_sha256": {"a.py": "not-a-hash"}})


if __name__ == "__main__":
    unittest.main()
