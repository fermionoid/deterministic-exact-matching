"""Tests for the lattice and graph checks in solid.md."""
from itertools import combinations, permutations, product
from math import gcd, prod
import random
import unittest

from solid import (adjacency, canonical, certificate, diagonal, edge_list,
                   fractional_obstruction, layers, matchings, relations)
from verify_solid import mobius
from verify_toric import core


def minors(a):
    """Independent rank and saturation index by determinant expansion."""
    for k in range(min(len(a), len(a[0])), 0, -1):
        index = 0
        for rows in combinations(a, k):
            for cols in combinations(range(len(a[0])), k):
                det = 0
                for p in permutations(cols):
                    inversions = sum(i > j for i, j in combinations(p, 2))
                    det += (-1)**inversions * prod(row[j] for row, j in zip(rows, p))
                index = gcd(index, det)
        if index:
            return k, index
    return 0, 1


class SolidTests(unittest.TestCase):
    def test_integer_elimination(self):
        rng = random.Random(27511)
        for i in range(180):
            m, n = rng.randint(1, 5), rng.randint(1, 5)
            a = [[rng.randint(-4, 4) for _ in range(n)] for _ in range(m)]
            if i % 3 == 0:
                a[-1] = [2*v for v in a[0]]
            diag = diagonal(a)
            self.assertEqual((len(diag), prod(diag)), minors(a))

    def test_canonical(self):
        e = [(0, 1), (0, 2), (0, 3), (1, 3), (1, 4), (4, 5)]
        key = canonical(adjacency(6, e))
        for p in permutations(range(6)):
            self.assertEqual(canonical(adjacency(6, [(p[i], p[j]) for i, j in e])), key)
        self.assertEqual([len(g) for g in layers(6)], [1, 1, 2, 4, 11, 34, 156])

    def test_prism(self):
        prism = [(3*j+i, 3*j+(i+1) % 3) for i in range(3) for j in range(2)]
        prism += [(0, 3), (1, 4), (2, 5)]
        obstruction = fractional_obstruction(adjacency(6, prism))
        self.assertEqual(sorted(map(len, obstruction)), [3, 3])
        self.assertIsNone(fractional_obstruction(adjacency(6, prism[1:])))

    def test_other_obstructions(self):
        for d in (4, 5, 6):
            g = adjacency(2*d+2, core(d))
            obstruction = fractional_obstruction(g)
            self.assertEqual(sorted(v for tile in obstruction for v in tile), list(range(len(g))))
            self.assertGreaterEqual(sum(len(t) % 2 for t in obstruction), 2)
            for t in obstruction:
                self.assertTrue(all(g[a] >> b & 1 for a, b in zip(t, t[1:] + t[:1])))
            self.assertEqual(certificate(len(g), edge_list(g)), (2*d, 1, []))

    def test_parallel_square(self):
        edges = [(0, 1), (0, 1), (2, 3), (2, 3)]
        self.assertEqual(certificate(4, edges, False), (4, 1, [1]))

    def test_k33(self):
        edges = list(product(range(3), range(3, 6)))
        pm = list(matchings(6, edges))
        self.assertEqual(list(relations(pm, edges, False)), [])
        self.assertEqual(certificate(6, edges), (6, 1, [1]))

    def test_index_two(self):
        edges = list(product(range(4), range(4, 8)))
        for order in (edges, edges[::-1], edges[3:] + edges[:3]):
            k, d, diag = certificate(8, order, False)
            self.assertEqual((k, d, len(diag), prod(diag)), (24, 14, 14, 2))
            self.assertEqual(certificate(8, order)[2], [1]*14)

    def test_mobius(self):
        for n in (8, 12):
            edges = mobius(n)
            self.assertIsNone(fractional_obstruction(adjacency(n, edges)))
            _, d, diag = certificate(n, edges)
            self.assertEqual(diag, [1]*d)


if __name__ == "__main__":
    unittest.main()
