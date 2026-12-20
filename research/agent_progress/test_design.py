"""Unit tests for conservative reuse and certificate verdict semantics."""
import tempfile
import unittest
from pathlib import Path
from design import QueryCache, status

class GateTests(unittest.TestCase):
    def test_hash_cache(self):
        with tempfile.TemporaryDirectory() as d:
            c=QueryCache(5000,Path(d))
            a=c.check("baseline","false",decl="")
            b=c.check("renamed","false",decl="")
            z=c.check("renamed","true",decl="")
            y=c.check("renamed","true",decl="")
            f=c.check("new-replay","false",decl="",force=True)
            self.assertEqual(a["status"],"unsat")
            self.assertTrue(b["reused"])
            self.assertEqual(a["query_sha256"],b["query_sha256"])
            self.assertEqual(z["status"],"sat")
            self.assertFalse(z["reused"])
            self.assertFalse(y["reused"])
            self.assertFalse(f["reused"])
    def test_expected_outcomes(self):
        def r(s,e):return dict(status=s,expected=e,passed=s==e)
        self.assertEqual(status([r("unsat","unsat"),r("sat","sat")]),"certified")
        self.assertEqual(status([r("unknown","unsat")]),"inconclusive")
        self.assertEqual(status([r("sat","unsat")]),"rejected")
        self.assertEqual(status([r("unsat","sat")]),"inconclusive")

if __name__=="__main__":unittest.main()
