"""Compare modulus-five classification algorithm with a separate enumerator."""
from itertools import combinations, product
import random
import unittest

import forbidden as fb
from test_forbidden import oracle
from test_sidon import BraceTests as _Cases
from verify_five import standard, function, nonaffine_witness


class FiveTests(unittest.TestCase):
    check_table = _Cases.check_table

    def test_exceptional_functions(self):
        for n in (3, 4, 5):
            w = standard(n)
            vals = function(n, w)
            left, right = nonaffine_witness(n, w)
            self.assertEqual(abs(sum(vals[p] for p in left)-sum(vals[p] for p in right)), 5)
            for scale in range(1, 5):
                for shift in range(5):
                    b = {(shift+scale*i) % 5 for i in range(3)}
                    edges = [(i, j, scale*v+shift*(i == 1)+7*(i-j)) for (i, j), v in w.items()]
                    self.assertEqual(oracle(n, edges, 5), b)
                    self.check_table(n, edges, 5, b)
                    self.assertIsNone(fb.witness(n, edges, 5, b))
            if n == 5:
                for i, j in w:
                    self.assertEqual({v for p, v in vals.items() if (i, j) in p}, {0, 1, 2})

    def test_tight_cuts(self):
        rng = random.Random(380132)
        for n in (3, 4, 5):
            for trial in range(12):
                w = standard(n)
                edges = [(a, b, c) for (a, b), c in w.items()]
                for k in range(n, 9):
                    i, j, c = edges.pop(rng.randrange(len(edges)))
                    edges.extend([(i, k, c+2), (k, k, 0), (k, j, -2)])
                for m in [5, 15, 10**21]:
                    new = [(i, j, c*(m//5)+18*(i-j)) for i, j, c in edges]
                    self.assertFalse(fb.feasible(9, new, m, {0, m//5, 2*m//5}))
                self.check_table(9, edges, 5, {0, 1, 2})
                edges.append((0, 8, rng.randrange(5)))
                self.check_table(9, edges, 5, {0, 1, 2})

    def test_interval_lift(self):
        rng = random.Random(515)
        for n in (6, 7, 8):
            for scale in range(1, 5):
                for extra in range(3):
                    edges = [(i, j, 16*(j-i)+scale*int(i in (1, 2) and i == j))
                             for i, j in product(range(n), repeat=2)]
                    edges.extend((i, i, 2*scale) for i in range(extra))
                    block = {(scale*i) % 5 for i in range(3)}
                    self.check_table(n, edges, 5, block)
                    self.assertEqual(fb.feasible(n, edges, 5, block), extra > 0)
            for trial in range(80):
                edges = []
                for i, j in product(range(n), repeat=2):
                    if i == j or rng.random() < .46:
                        weight = rng.randrange(5) if trial % 2 or i == 0 else int(i == j and i < 3)
                        edges.append((i, j, weight + 17*(i-j)))
                        if rng.random() < .04:
                            edges.append((i, j, rng.randrange(-9, 9)))
                b = set(rng.sample(range(5), 3))
                self.check_table(n, edges, 5, b)

    def test_all_triples_unless_four(self):
        rng = random.Random(1058)
        for m in range(3, 32):
            if m % 4 == 0:
                continue
            edges = [(i, j, rng.randrange(-m, m)) for i, j in product(range(5), repeat=2)
                     if i == j or rng.random() < .46]
            sums = oracle(5, edges, m)
            for x, y in combinations(range(1, m), 2):
                b = {0, x, y}
                self.assertEqual(fb.feasible(5, edges, m, b), bool(sums-b))


del _Cases
if __name__ == "__main__":
    unittest.main()
