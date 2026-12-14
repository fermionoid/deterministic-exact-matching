import unittest
from itertools import combinations, product
from random import Random

from bvn3 import (_UNKNOWN, _decide, _finish, _reduce, _support, _three,
                  Inconclusive, avoiding, mod3)
from solid import edge_list, fractional_obstruction, layers
from verify_bvn3 import signed
from verify_holes import brute
from verify_ports import run


class ThreeTests(unittest.TestCase):
    def check(self, n, edges, m, sets):
        table = brute(n, edges, m)([])
        if m == 3:
            got = mod3(n, edges)
            self.assertEqual(set(table), set(got))
            for value, ids in got.items():
                self.witness(n, edges, ids, m, value)
        for banned in sets:
            want = set(table)-{b % m for b in banned}
            found = avoiding(n, iter(edges), banned, m)
            if not want:
                self.assertIsNone(found, (n, edges, m, banned))
            else:
                self.assertIsNotNone(found)
                actual = sum(edges[i][2] for i in found) % m
                self.assertIn(actual, want)
                self.witness(n, edges, found, m, actual)

    def witness(self, n, edges, ids, m, value):
        self.assertEqual(sorted(x for i in ids for x in edges[i][:2]), list(range(n)))
        self.assertEqual(sum(edges[i][2] for i in ids) % m, value)

    def test_boundaries(self):
        self.assertEqual(mod3(0, []), {0: frozenset()})
        self.assertEqual(mod3(3, [(1, 2, 1)]), {})
        self.assertEqual(avoiding(0, [], [1]), frozenset())
        self.assertIsNone(avoiding(0, [], [0]))
        self.assertIsNone(avoiding(2, [(1, 0, 5)], [1, 3], 2))
        for n, edges in ((2, [(0, 1, -3)]), (0, []), (2, [])):
            self.check(n, edges, 1, [[], [0]])
        for n, edges in ((-2, []), (2, [(1, 2, 3)]), (4, [(0, 0, 1)])):
            with self.assertRaises(ValueError):
                mod3(n, edges)
        with self.assertRaises(ValueError):
            avoiding(2, [], [], 0)
        with self.assertRaises(ValueError):
            avoiding(2, [], [1, 2, 3])
        with self.assertRaises(ValueError):
            avoiding(2, [], ["a"])

    def test_signed_examples(self):
        for tri in (False, True):
            for extra in ({}, {0: 1, 3: 2, 8: 1, 11: 1}):
                n, E = signed(tri, extra)
                self.assertEqual(set(mod3(n, E)), {0, 1})
                self.check(n, E, 3, [[0, 1], [1, 2], [0, 2]])

    def test_odd_adjustment(self):
        # A bipartite tree fixes the potentials. With a nontrivial odd
        # chord the residual is constant up to a side-dependent sign.
        n = 4
        q = (1 << 93)+14
        m = 3*q
        e = [(0, 1, 0), (0, 2, 0), (0, 3, 0),
             (1, 2, 1), (1, 3, 1+q), (2, 3, 1-q)]
        self.assertIsNotNone(_reduce(n, e, m))
        self.check(n, e, m, [[1, 1+q], [1, 1-q], [1], [1, 2]])
        e[-1] = 2, 3, 2
        self.assertIsNone(_reduce(n, e, m))
        self.check(n, e, m, [[1, 1+q], [1, 1-q]])

    def test_quotient_after_unused_edges(self):
        edges = [(0, 1, 3), (0, 1, -1), (2, 3, 3), (1, 2, 4), (1, 2, 5)]
        self.assertEqual(_support(4, edges, 12)[1], [0, 1, 2])
        self.check(4, edges, 12, [[2, 6], [6, 10], [2, 8], [6, -6]])

    def test_self_reduction(self):
        edges = [(i, i+1, w) for i in range(0, 10, 2) for w in (1, 0)]
        self.assertIs(_three(10, edges, 3, None), _UNKNOWN)
        self.check(10, edges, 3, [[0, 1], [0, 2], [1, 2], [0]])
        self.check(10, edges, 7, [[0, 1], [4, 5]])
        self.check(10, edges, 6, [[0, 3], [2, 4], [1, 2]])
        self.assertIs(_decide(4, edges[:4], 7, {0, 1}), _UNKNOWN)
        with self.assertRaises(Inconclusive):
            _finish(2, [(0, 1, 0)], 3, {0})

    def test_all_six_vertex_shapes(self):
        rng = Random(67)
        for g in list(layers(6))[-1]:
            if fractional_obstruction(g) is None:
                e = [(u, v, rng.randint(-32, 32)) for u, v in edge_list(g)]
                self.check(6, e, 3, list(combinations(range(3), 2)))
                self.check(6, e, 10, [[], [0, 5], [1], [0, 2], [4, 6]])

    def test_wheels_and_parallel_copies(self):
        rng = Random(97)
        for k in (3, 5, 7, 11):
            rim = [(i, (i+1) % k) for i in range(k)]
            wheel = rim+[(i, k) for i in range(k)]
            for m in (2, 3, 4, 5, 9, 12, 19):
                pairs = wheel+[rng.choice(wheel) for _ in range(3)]
                E = [(u, v, rng.randint(-11, 11)) for u, v in pairs]
                one = next(iter(brute(k+1, E, m)([])))
                self.check(k+1, E, m, [[one, one+d] for d in (0, 1, m//2, m//3)])

    def test_small_complete_bipartite(self):
        for w in product(range(3), repeat=4):
            E = [(i, 2+j, w[2*i+j]) for i, j in product(range(2), repeat=2)]
            self.check(4, E, 3, [[0, 2], [0, 1], [1, 2]])

    def test_ports(self):
        self.assertEqual(run(), {
            "two turns": {"odd": 418, "survive": 144},
            "column": {"labels": 124, "odd": 32},
            "triangle, one link": {"odd": 129, "survive": 183},
            "triangle, other row": {"odd": 12},
            "triangle, last entrances": {"labels": 112, "odd": 190, "order": 4},
        })


if __name__ == "__main__":
    unittest.main()
