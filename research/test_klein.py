"""Small-instance cross-checks for the Klein four-group matching algorithm."""
import unittest
from functools import reduce
from itertools import combinations, product
from operator import xor
from random import Random

import klein


def truth(n, edges):
    """Independent subset DP indexed by the set of previously selected columns."""
    states = {(0, 0)}
    for row in range(n):
        states = {(mask | (1 << j), total ^ w)
                  for i, j, w in edges if i == row
                  for mask, total in states if not mask >> j & 1}
    return {v for _, v in states}


class KleinTests(unittest.TestCase):
    def check(self, n, edges):
        actual = truth(n, edges)
        self.assertEqual(klein.residues(n, iter(edges)), actual)
        for s in range(4):
            chosen = klein.find_matching(n, (list(e) for e in edges), s)
            if s not in actual:
                self.assertIsNone(chosen)
                continue
            self.assertEqual(sorted(i for i, _, _ in chosen), list(range(n)))
            self.assertEqual(sorted(j for _, j, _ in chosen), list(range(n)))
            self.assertTrue(all(e in edges for e in chosen))
            self.assertEqual(reduce(xor, (w for _, _, w in chosen), 0), s)

    def test_basic(self):
        self.check(0, [])
        self.check(1, [])
        self.check(1, [(0, 0, i) for i in range(4)])
        self.check(3, [(0, 0, 1), (1, 0, 2), (2, 1, 0), (2, 2, 1)])
        for labels in product(range(4), repeat=4):
            self.check(2, [(i//2, i%2, w) for i, w in enumerate(labels)])

    def test_invalid_inputs(self):
        for n, edges, s in [(-1, [], 0), (1, [(0, 1, 2)], 0), (1, [(0, 0, 4)], 1),
                            (1, [(0, 0, -1)], 0), (2, [], 4)]:
            with self.assertRaises(ValueError):
                klein.feasible(n, edges, s)

    def test_colored_examples(self):
        # The three possible states 0, 1, 2, but not the combination 3.
        for n in range(2, 9):
            edges = [(i, i, 0) for i in range(n)] + [(0, 0, 1), (0, 0, 2)]
            self.assertEqual(klein.residues(n, edges), {0, 1, 2})
            self.check(n, edges)
            self.check(n, edges + [(1, 1, 2)])
        # Two choices in each diamond. The opposite label appears on switching.
        edges = [(i, i, 0) for i in range(6)]
        edges += [(0, 1, 0), (1, 3, 0), (0, 2, 3), (2, 3, 0),
                  (3, 4, 2), (4, 0, 0), (3, 5, 1), (5, 0, 0)]
        self.assertEqual(klein.residues(6, edges), {0, 1, 2})
        self.check(6, edges)

    def test_arbitrary_sparse_and_parallel(self):
        rng = Random(42191421)
        for n in range(1, 9):
            for _ in range(40):
                edges = [(i, j, rng.randrange(4)) for i, j in product(range(n), repeat=2)
                         if rng.random() < .32]
                if rng.randrange(2):
                    edges += [(i, i, rng.randrange(4)) for i in range(n)]
                edges += [(rng.randrange(n), rng.randrange(n), rng.randrange(4))
                          for _ in range(rng.randrange(n+1))]
                self.check(n, edges)

    def test_scc_tables_all_boundaries(self):
        rng = Random(14014)
        for n in range(1, 7):
            for _ in range(10):
                ref = [(i, i, 0) for i in range(n)]
                edges = ref + [(i, j, rng.randrange(4))
                               for i, j in product(range(n), repeat=2) if rng.random() < .28]
                adj = klein._arcs(n, edges, ref)
                expected = truth(n, edges)
                for size in range(n+1):
                    for choice in combinations(range(n), size):
                        t = set(choice)
                        for bit in (1, 2):
                            blocks = klein._blocks(adj, t, bit)
                            if blocks is not None:
                                self.assertEqual(klein._table(adj, t, bit, blocks), expected)

    def test_large_threshold_and_projection(self):
        self.assertIsNone(klein._cutoff(1 << 10000))
        for n in range(1, 9):
            adj = [[(i, i%3 + 1, (i, i, i%3+1))] for i in range(n)]
            for bit in (1, 2):
                mass = sum(bool(row[0][1] & bit) for row in adj)
                projection = klein._projection(adj, bit)
                self.assertEqual(klein._large_packing(projection, 1), mass > 0)
                self.assertFalse(klein._large_packing(projection, mass + 1))


if __name__ == "__main__":
    unittest.main()
