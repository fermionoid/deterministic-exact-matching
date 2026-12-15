"""Regression and certificate tests for cut-based Exact Matching."""

from copy import deepcopy
from math import comb
import unittest
from unittest.mock import patch

from decision_cases import two_pools, shutters, corridor, bottleneck, generate
import learned_cuts as c


class CertificateTests(unittest.TestCase):
    def check(self, graph, want, **flags):
        answer = c.solve(graph, **flags)
        self.assertEqual(answer["verdict"], want)
        with patch.object(c, "max_matching", side_effect=AssertionError("unwanted oracle")):
            self.assertEqual(c.verify(graph, answer), want != "unknown")
        return answer

    def test_boundaries(self):
        self.check(dict(n=0, edges=[], r=0), "yes")
        self.check(dict(n=0, edges=[], r=1), "no")
        self.check(dict(n=3, edges=[(0, 1, 1), (1, 2, 0)], r=0), "no")
        self.check(dict(n=8, edges=[(1, 2, 1)], r=0), "no")
        self.check(dict(n=4, edges=[(0, 1, 0), (1, 2, 0)], r=0), "no")
        self.check(dict(n=2, edges=[(1, 0, 0), (0, 1, 1)], r=-1), "no")
        self.check(dict(n=2, edges=[(1, 0, 0), (0, 1, 1)], r=1), "yes")

    def test_small_width(self):
        q = two_pools()
        self.check(q, "unknown", bounded=True, width=2)
        self.check(q, "unknown", bounded=True, rounds=1)
        self.check(dict(q, r=q["r"] - 1), "yes", bounded=True)
        self.check(dict(q, r=q["r"] + 1), "yes", bounded=True)

    def test_two_conflicts(self):
        q = two_pools()
        self.assertEqual((q["n"], len(q["edges"]), q["r"]), (426, 765, 132))
        z = self.check(q, "no", bounded=True)
        self.assertEqual(z["stats"]["trials"], 2)
        self.assertEqual(z["stats"]["variables"], 22)
        a = ["odd", list(range(9, 19))]
        b = ["odd", list(range(19, 31))]
        self.assertTrue(c.verify(q, dict(verdict="no", cuts=[a, b])))
        for cuts in ([a], [b], [], [["odd", [426]]], [["fake", [0]]]):
            self.assertFalse(c.verify(q, dict(verdict="no", cuts=cuts)))

    def test_grouped_boundary(self):
        q = bottleneck(2)
        z = self.check(q, "no", sweep=False)
        self.assertEqual(len(z["cuts"]), 1)
        self.assertEqual(z["cuts"][0][0], "boundary")
        a = self.check(q, "no", sweep=False, parity=False)
        self.assertEqual(a["stats"]["trials"], comb(7, 4))

    def test_gate(self):
        q = shutters(1)
        z = self.check(q, "no")
        self.assertEqual(sum(a == "sweep" for a, b in z["cuts"]), 2)
        self.assertEqual(z["stats"]["trials"], 1)
        self.assertFalse(
            c.verify(q, dict(z, cuts=[pair for pair in z["cuts"] if pair[0] != "sweep"]))
        )
        self.assertFalse(c.verify(q, dict(z, cuts=z["cuts"][:-1])))
        old = self.check(q, "no", sweep=False)
        self.assertGreaterEqual(len(old["cuts"]), comb(6, 3))

    def test_target_change(self):
        q = generate("shutters")
        self.assertEqual((q["n"], q["r"]), (296, 106))
        z = self.check(q, "no", bounded=True)
        self.assertEqual((z["stats"]["trials"], z["stats"]["width"]), (1, 84))
        for total in (105, 107):
            q2 = dict(q, r=total)
            positive = self.check(q2, "yes", bounded=True)
            self.assertFalse(c.verify(q2, z))
            self.assertFalse(c.verify(q, positive))
            bad = deepcopy(positive)
            bad["witness"][0] = bad["witness"][1]
            self.assertFalse(c.verify(q2, bad))

    def test_linear_cuts(self):
        z = self.check(corridor(2), "no", parity=False, sweep=False)
        self.assertEqual(z["stats"]["trials"], 2 * comb(6, 4))


if __name__ == "__main__":
    unittest.main()
