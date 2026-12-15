from itertools import product
from random import Random
from unittest import TestCase

from skew import corner, weighted, unit, sphere, power
from verify_skew import SEED, triples, count_closed, check, inspect
from transfer_cost import coefficient, evaluate


class SkewTests(TestCase):
    def test_signs(self):
        # The reverse orientation is the only one with a completing row.
        pts = [(3, 1), (3, 3), (1, 2)]
        self.assertEqual(corner(4, pts), (3, 3, -2, 2))
        for build in (weighted, unit):
            self.assertEqual(count_closed(build(4, pts)), 1)

    def test_limits(self):
        self.assertIsNone(corner(5, []))
        with self.assertRaises(ValueError):
            weighted(1, []).closed()
        with self.assertRaises(ValueError):
            unit(2, [(2, 0)])
        with self.assertRaises(ValueError):
            power(3, [(0, 0), (0, 2), (1, 0)], 2)
        with self.assertRaises(ValueError):
            sphere(1, 0)

    def test_optional_endpoints(self):
        no = [(0, 0), (0, 2), (1, 0), (1, 2)]
        yes = [(0, 0), (0, 2), (2, 0), (2, 2)]
        self.assertEqual(triples(no), 0)
        self.assertEqual(triples(yes), 2)
        for pts in (no, yes):
            for build in (weighted, unit):
                g = build(3, pts)
                self.assertEqual(g.d, 12)
                check(g, triples(pts), build == unit, full=True)

    def test_count_duplicate_third(self):
        # Four ordered triples, two distinct ordered pairs with a completing row.
        self.assertEqual(count_closed(weighted(2, product(range(2), repeat=2))), 2)

    def test_digits(self):
        m, p = power(6, SEED, 3)
        self.assertEqual((m, len(p)), (216, 729))
        self.assertIsNone(corner(m, p))
        for w, n in ((2, 5), (3, 3)):
            order, a = sphere(w, n)
            self.assertIsNone(corner(order, a))
            self.assertEqual(len(a), len(set(a)))

    def test_random(self):
        rng = Random(544)
        for n in range(3, 8):
            for _ in range(8):
                pts = rng.sample(list(product(range(n), repeat=2)), rng.randint(1, 7))
                g = weighted(n, pts)
                self.assertEqual(count_closed(g), triples(pts))
                k = len(pts)
                self.assertEqual(evaluate(g.n, k, k, g.edges, g.d,
                                          [1]*len(g.edges), bipartite=True)[0], k)
                a = coefficient(g.n, k, k, g.edges, g.d, [1]*len(g.edges), bipartite=True)
                self.assertTrue(all(bool(x) == (i == j) for i, r in enumerate(a)
                                    for j, x in enumerate(r)))
                inspect(unit(n, pts))
