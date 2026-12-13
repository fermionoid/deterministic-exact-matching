"""Independent tests of the generalized brace algorithm and its port invariant."""
from itertools import combinations, product
from math import gcd
import random
import unittest

import forbidden as fb
import sidon
from test_forbidden import oracle


class BraceTests(unittest.TestCase):
    def check_table(self, n, e, m, b):
        vals = oracle(n, e, m)
        self.assertEqual(fb.feasible(n, e, m, b), bool(vals-b))
        if not vals:
            return
        d = fb._support(n, e)
        self.assertEqual(sidon.outside(d, m, b), bool(vals-b))
        if len(d[-1]) > 1:
            return
        g = {}
        for i, j, w in d[2]:
            g.setdefault((i, j), set()).add(w % m)
        t = sidon._ports(n, g, m, b)
        true = {j: oracle(n-1, fb._remove(e, 0, j), m) for u, j in g if u == 0}
        if all(any({(h+y) % m for h in s} <= b for y in range(m)) for s in true.values()):
            self.assertEqual(t, true)
        else:
            self.assertIsNone(t)

    def test_remaining_triples(self):
        for m in range(3, 10):
            for a, b in combinations(range(1, m), 2):
                if gcd(m, a, b) != 1:
                    continue
                target = {0, a, b}
                if m >= 7:
                    self.assertTrue(sidon.is_sidon(target, m) or fb._height(sorted(target), m))
                if m == 6:
                    self.assertTrue(len({x % m for x in target}) == 3)
                    self.assertTrue(len({x % 3 for x in target}) == 2 or any(
                        {k, (k+1) % 6, (k+2) % 6} == target for k in target))

    def test_sidon_examples(self):
        for m, b in [(7, {0, 1, 3}), (13, {0, 1, 3, 9}), (31, {0, 1, 3, 8, 12, 18})]:
            self.assertTrue(sidon.is_sidon(b, m))
            for n in range(4, 8):
                e = [(i, j, (j-i)*37 + (sorted(b)[j % len(b)] if i == 1 else 0))
                     for i, j in product(range(n), repeat=2)]
                self.check_table(n, e, m, b)
                e.append((2, 0, -33))
                self.check_table(n, e, m, b)

    def test_conditional_tables(self):
        rng = random.Random(61249)
        for m, b in [(6, {0, 1, 2}), (6, {0, 1, 3}), (6, {0, 3, 4}),
                     (7, {0, 1, 3}), (13, {0, 1, 3, 9})]:
            for n in range(1, 8):
                for rep in range(100):
                    rate = rng.uniform(.17, .75)
                    edges = []
                    for i, j in product(range(n), repeat=2):
                        if i != j and rng.random() >= rate:
                            continue
                        for _ in range(1+(rng.random() < .055)):
                            if rep % 4 == 0:
                                z = rng.choice(sorted(b)) if i in (1, 3) else 0
                            elif rep % 4 == 1:
                                z = rng.choice((0, 3)) if i != 2 else rng.choice((0, 1, 3))
                            elif rep % 4 == 2:
                                z = rng.randrange(m)
                            else:
                                z = rng.randrange(2) if i < 2 else 0
                            edges.append((i, j, z+14*i-14*j))
                    self.check_table(n, edges, m, b)

    def test_six_arithmetic_and_projection(self):
        for n in range(4, 7):
            # Consecutive values 5, 0, 1. The marker lies outside the two varying rows.
            e = [(i, j, int(i == j and i in (1, 2))-int(i == 3))
                 for i, j in product(range(n), repeat=2)]
            self.check_table(n, e, 6, {5, 0, 1})
            e += [(2, 3, -1)]
            self.check_table(n, e, 6, {5, 0, 1})
            e = [(i, j, (j-i)*11+(3 if i == j else 0)+(i == 1 and j == 2))
                 for i, j in product(range(n), repeat=2)]
            self.check_table(n, e, 6, {0, 1, 3})
        for k in [2, 7, 10**33]:
            m = 6*k
            e = [(i, j, k*(i == j and i <= 2)+1) for i, j in product(range(5), repeat=2)]
            b = {5, 5+k, 5+2*k}
            self.assertTrue(fb.feasible(5, e, m, b))
            result = fb.witness(5, e, m, b)
            self.assertEqual(sum(x[2] for x in result) % m, 5+3*k)

    def test_six_signed_subdivision(self):
        for n in range(3, 10):
            # A triple obstruction for the lift 0,1,2 on K33, retained by odd subdivisions.
            e = [(i, j, 2*int((j-i) % 3 == 1)) for i, j in product(range(3), repeat=2)]
            for x in range(3, n):
                i, j, w = e.pop(0)
                e += [(i, x, w), (x, x, 0), (x, j, 0)]
            self.check_table(n, e, 6, {0, 1, 2})
            self.assertEqual(oracle(n, e, 6), {0, 2})


if __name__ == "__main__":
    unittest.main()
