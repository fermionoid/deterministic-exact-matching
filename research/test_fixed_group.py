"""Tests for the proposed fixed-group algorithm; see fixed-group.md."""
import unittest
from itertools import product
from random import Random

from fixed_group import Group


def enumerate_sums(n, edges, orders):
    """Direct enumeration, with no reference matching or subgroup decomposition."""
    values = set()

    def visit(row, used, total):
        if row == n:
            values.add(tuple(x % m for x, m in zip(total, orders)))
            return
        for i, j, label in edges:
            if i == row and j not in used:
                visit(row+1, used | {j}, tuple(x+y for x, y in zip(total, label)))
    visit(0, set(), (0,)*len(orders))
    return values


def check(group, n, edges, all_budgets=False):
    expected = enumerate_sums(n, edges, group.orders)
    norm = list(group._prepare(n, edges))
    if all_budgets:
        for k in range(n+1):
            candidates = group._estimate(n, norm, group.full, k)
            assert expected <= candidates
            if k == n:
                assert candidates == expected
    got = group.witnesses(n, iter(edges))
    assert got.keys() == expected, (edges, got, expected)
    for value, matching in got.items():
        assert all(e in edges for e in matching)
        assert sorted(i for i, _, _ in matching) == list(range(n))
        assert sorted(j for _, j, _ in matching) == list(range(n))
        recomputed = tuple(sum(g[k] for _, _, g in matching) % m
                           for k, m in enumerate(group.orders))
        assert recomputed == value
    return len(expected)


def random_graph(rng, orders, n):
    edges = []
    for i in range(n):
        for j in range(n):
            for _ in range(int(i == j or rng.random() < .4) + int(rng.random() < .08)):
                edges.append((i, j, tuple(rng.randrange(-m, 2*m) for m in orders)))
    rng.shuffle(edges)
    return edges


class Checks(unittest.TestCase):
    def test_empty(self):
        for orders in ((), (1,), (2, 3, 4)):
            g = Group(orders)
            self.assertEqual(g.witnesses(0, []), {g.zero: []})
            self.assertEqual(g.witnesses(1, []), {})
            self.assertIsNone(g.find_matching(1, [], g.zero))

    def test_parallel(self):
        g = Group((2, 4))
        edges = [(0, 0, (-1, -2)), (0, 0, (1, 2)), (0, 0, (0, 2))]
        self.assertEqual(g.find_matching(1, edges, (1, 6)), [edges[0]])
        self.assertIsNone(g.find_matching(1, edges, (0, 0)))
        self.assertEqual(check(g, 1, edges, True), 2)

    def test_subgroup(self):
        group = Group((2, 4))
        self.assertEqual(group.span([(1, 1)]), {(0, 0), (1, 1), (0, 2), (1, 3)})
        self.assertEqual(group.span([]), {(0, 0)})

    def test_adaptive_retry(self):
        g = Group((7,))
        edges = [(0, 0, (0,)), (0, 1, (1,)), (1, 0, (0,)), (1, 1, (0,))]
        self.assertEqual(g._estimate(2, edges, g.full, 0), g.full)
        self.assertIsNone(g._extend(2, edges, (3,), 0))
        self.assertEqual(g._estimate(2, edges, g.full, 1), {(0,), (1,)})
        self.assertEqual(check(g, 2, edges, True), 2)

    def test_wrong_greedy_branch(self):
        # The first choice seems possible at budget zero, then fails.
        group = Group((7,))
        edges = [(i, i, (0,)) for i in range(3)]
        edges += [(0, 1, (2,)), (1, 0, (0,)), (1, 2, (1,)), (2, 1, (0,))]
        self.assertIsNone(group._extend(3, sorted(edges), (2,), 0))
        self.assertEqual(group.find_matching(3, edges, (2,)),
                         [(0, 1, (2,)), (1, 0, (0,)), (2, 2, (0,))])
        self.assertEqual(check(group, 3, edges, True), 3)

    def test_topological_boundaries(self):
        # Cycle(s) must pass through the deleted rows. The three internal SCCs
        # have a nontrivial proper subgroup, with nonconstant potentials.
        n = 8
        edges = [(i, i, (0,)) for i in range(n)]
        edges += [(0, 2, (1,)), (1, 3, (2,)), (3, 4, (3,)), (2, 5, (0,)),
                  (4, 6, (-1,)), (5, 7, (4,)), (6, 0, (5,)), (7, 1, (8,))]
        for i in (2, 4, 6):
            edges += [(i, i+1, (1,)), (i+1, i, (2,))]
        check(Group((12,)), n, edges, True)

    def test_noncyclic(self):
        rng = Random(140713)
        for orders in ((2, 2, 2), (3, 3), (4, 2), (2, 6)):
            group = Group(orders)
            for _ in range(12):
                check(group, 4, random_graph(rng, orders, 4), True)

    def test_cyclic_and_trivial(self):
        rng = Random(140887)
        for m in range(1, 10):
            group = Group((m,))
            for _ in range(5):
                check(group, 4, random_graph(rng, (m,), 4), True)

    def test_domain(self):
        with self.assertRaises(ValueError):
            Group((0,))
        g = Group((2, 3))
        with self.assertRaises(ValueError):
            g.find_matching(0, [], (0,))
        with self.assertRaises(ValueError):
            g.witnesses(1, [(0, 1, (1, 1))])
        with self.assertRaises(ValueError):
            g.witnesses(1, [(0, 0, (2,))])


if __name__ == "__main__":
    unittest.main()
