import unittest
from itertools import combinations
from random import Random

import networkx as nx

from holes import ConstantGraph, NotConstant, spectrum
from verify_holes import brute, check, constant_labels


class HoleTests(unittest.TestCase):
    def test_conventions(self):
        self.assertEqual(ConstantGraph(0, []).delete([]), {0: frozenset()})
        self.assertEqual(ConstantGraph(2, [(1, 0, -9)]).delete([0]), {})
        self.assertEqual(ConstantGraph(2, [(1, 0, -9)], 5).baseline, 1)
        self.assertEqual(spectrum(3, [(1, 2, 0)]), (frozenset(), {}))
        with self.assertRaises(ValueError):
            ConstantGraph(4, [(0, 1, 0)])
        with self.assertRaises(ValueError):
            ConstantGraph(2, [(1, 1, 1)])
        with self.assertRaises(ValueError):
            ConstantGraph(2, [(1, 0, 1)]).delete([2])

    def test_nonconstant(self):
        with self.assertRaises(NotConstant):
            ConstantGraph(2, [(0, 1, 2), (1, 0, 0)])
        with self.assertRaises(NotConstant):
            ConstantGraph(4, [(0, 1, 1), (1, 2, 0), (2, 3, 0), (3, 0, 0)])
        edges = [(0, 1, 1), (0, 2, 0), (1, 2, 1), (0, 3, 0),
                 (1, 4, 0), (2, 5, 1), (3, 4, 0), (4, 5, 1)]
        with self.assertRaises(NotConstant):
            ConstantGraph(6, edges, 7)

    def test_unusable_edges_become_essential(self):
        edges = [(i, (i+1) % 8, 0) for i in range(8)]+[(0, 4, 4), (0, 2, 7)]
        h = ConstantGraph(8, edges)
        self.assertEqual(h.baseline, 0)
        self.assertEqual(set(h.delete([1, 5])), {4, 7})
        self.assertTrue(all(ids & {8, 9} for ids in h.delete([1, 5]).values()))
        check(8, edges, limit=8)

    def test_nested_barriers(self):
        edges = [(0, 1, 54), (0, 5, 32), (1, 2, 94), (1, 5, 45), (2, 3, 88),
                 (2, 4, 94), (3, 4, 83), (4, 5, 67)]
        result = check(6, edges, 101, 6)
        self.assertGreaterEqual(result["barriers"], 2)
        self.assertGreater(result["varied"], 0)

    def test_parallel_and_negative(self):
        edges = [(0, 1, 1), (2, 3, -3), (4, 5, 8), (0, 2, 7),
                 (0, 2, -1), (0, 2, 101), (2, 0, 7), (2, 3, -3)]
        self.assertEqual(set(ConstantGraph(6, edges).delete([1, 3])), {7, 15, 109})
        check(6, edges, limit=6)
        check(6, edges, 4, 6)

    def test_petersen_exception(self):
        edges = [(u, v, int(u < 5 and v < 5)) for u, v in nx.petersen_graph().edges]
        h = ConstantGraph(10, edges, 2)
        self.assertEqual(h.baseline, 0)
        self.assertEqual(set(h.delete([0, 2])), {0, 1})
        check(10, edges, 2, 4)
        with self.assertRaises(NotConstant):
            ConstantGraph(10, edges)

    def test_two_separations(self):
        pairs = [e for i in range(2, 12, 2) for e in combinations(range(i-2, i+2), 2)]
        edges = constant_labels(Random(33), 12, pairs, 5)
        result = check(12, edges, 5, 4)
        self.assertEqual(result["two_cuts"], 4)
        self.assertGreater(result["varied"], 0)

    def test_large_brick_even_modulus(self):
        edges = [(i, j, 1+4*i+2*j) for i in range(12) for j in range(i)]
        for mod in (0, 8, 13):
            check(12, edges, mod, queries=[[], [0, 5], [0, 1, 4, 8]])
            with self.assertRaises(NotConstant):
                ConstantGraph(12, edges+[(0, 5, 0)], mod)

    def test_long_deviation(self):
        # Upper triangular graph with a single return. Choosing it allows
        # a path of any length 1,...,n-1 through the off-diagonal reds.
        n = 14
        edges = [(2*i, 2*j+1, int(j > i)) for i in range(n) for j in range(i, n)]
        edges.append((2*n-2, 1, 0))
        self.assertIsNone(spectrum(2*n, edges, max_deleted=0))
        active, out = spectrum(2*n, edges, max_deleted=2)
        self.assertEqual(len(active), 2)
        self.assertEqual(set(out), set(range(n)))
        for z, ids in out.items():
            self.assertEqual(z, sum(edges[e][2] for e in ids))
            self.assertEqual(sorted(v for e in ids for v in edges[e][:2]), list(range(2*n)))

    def test_exact_general_graphs(self):
        rng = Random(57)
        for n in (4, 6, 8):
            for _ in range(8):
                edges = [(u, v, rng.randrange(2)) for u, v in combinations(range(n), 2)
                         if rng.random() < .57]
                for mod in (0, 3):
                    active, found = spectrum(n, edges, mod)
                    self.assertEqual(set(found), set(brute(n, edges, mod)([])))
                    if found:
                        self.assertEqual(len(brute(n, edges, mod)(active)), 1)
                    for w, ids in found.items():
                        self.assertEqual(sorted(v for e in ids for v in edges[e][:2]),
                                         list(range(n)))
                        raw = sum(edges[e][2] for e in ids)
                        self.assertEqual(w, raw % mod if mod else raw)


if __name__ == "__main__":
    unittest.main()
