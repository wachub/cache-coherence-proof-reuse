"""Test provenance preservation, strict invalidation and corruption handling."""
import json
import tempfile
import unittest
from pathlib import Path

from collect_evidence import LAYERS
from evidence_cache import (MANIFEST, cache_key, proof_inputs, render, seal,
                            validate)


class EvidenceCacheTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.proofs = self.root / "proof-output"
        self.generated = self.root / "generated"
        for layer in LAYERS:
            source = self.root / "tools" / f"parameterized_{layer}.py"
            source.parent.mkdir(exist_ok=True)
            source.write_text("# test proof")
            directory = self.proofs / layer
            directory.mkdir(parents=True)
            (directory / "q.smt2").write_text("(check-sat)\n")
            (directory / "q.stdout").write_text("unsat\n")
            (directory / "summary.json").write_text(json.dumps({
                "passed": True, "solver": "test",
                "checks": [{"name": "q", "status": "unsat", "expected": "unsat", "passed": True}]
            }))
        for path in (".github/workflows/cav-paper.yml",
                     "paper/cav/scripts/collect_evidence.py",
                     "paper/cav/scripts/run_evidence.sh",
                     "paper/cav/scripts/evidence_cache.py"):
            f = self.root / path
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_text("# fixture")
        self.inputs = {"sources": proof_inputs(self.root),
                       "solver": {"version": "test", "sha256": "a" * 64},
                       "timeout_ms_per_query": 30000}
        self.proved = "1" * 40
        self.rendered = "2" * 40
        seal(self.proofs, self.inputs, self.proved, "https://example.org/replay")

    def test_prose_does_not_invalidate_proof_inputs(self):
        (self.root / "paper/cav/main.tex").write_text("Changed abstract")
        self.assertEqual(proof_inputs(self.root), self.inputs["sources"])

    def test_proof_change_invalidates(self):
        (self.root / "tools/parameterized_progress.py").write_text("# changed proof")
        changed = {**self.inputs, "sources": proof_inputs(self.root)}
        self.assertNotEqual(cache_key(changed), cache_key(self.inputs))
        with self.assertRaises(ValueError):
            validate(self.proofs, changed)

    def test_solver_change_invalidates(self):
        changed = {**self.inputs, "solver": {"version": "test", "sha256": "b" * 64}}
        with self.assertRaises(ValueError):
            validate(self.proofs, changed)

    def test_tampered_raw_result_rejected(self):
        (self.proofs / "progress/q.stdout").write_text("unknown\n")
        with self.assertRaises(ValueError):
            validate(self.proofs, self.inputs)

    def test_missing_query_rejected(self):
        (self.proofs / "line/q.smt2").unlink()
        with self.assertRaises(ValueError):
            validate(self.proofs, self.inputs)

    def test_reuse_keeps_proof_commit_and_labels_cache(self):
        evidence = render(self.proofs, self.generated, self.inputs,
                          self.rendered, "reuse", self.root)
        self.assertEqual(evidence["source_commit"], self.proved)
        self.assertEqual(evidence["render_commit"], self.rendered)
        self.assertEqual(evidence["replay_mode"], "reuse")
        self.assertEqual(evidence["total"]["checks"], 5)
        self.assertIn("Validated cached SMT outcomes",
                      (self.generated / "evidence.tex").read_text())

    def test_stale_proof_not_labelled_fresh(self):
        with self.assertRaises(ValueError):
            render(self.proofs, self.generated, self.inputs,
                   self.rendered, "fresh", self.root)

    def test_manifest_invalid_sha_rejected(self):
        p = self.proofs / MANIFEST
        value = json.loads(p.read_text())
        value["source_commit"] = "not-a-sha"
        p.write_text(json.dumps(value))
        with self.assertRaises(ValueError):
            validate(self.proofs, self.inputs)


if __name__ == "__main__":
    unittest.main()
