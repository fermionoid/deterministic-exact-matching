"""Cross-check the forbidden-sum algorithms by independent matching enumeration."""
from itertools import combinations, combinations_with_replacement, permutations, product
import random
import unittest

import forbidden as fb


def oracle(n, edges, m):
    by_row = [[] for _ in range(n)]
    for i, j, w in edges:
        by_row[i].append((j, w))
    values = set()

    def rec(i, used, total):
        if i == n:
            values.add(total % m)
            return
        for j, w in by_row[i]:
            if j not in used:
                rec(i+1, used | {j}, total+w)
    rec(0, set(), 0)
    return values


class ForbiddenTests(unittest.TestCase):
    def compare(self, n, edges, m, b, fallback=False, check_witness=True):
        target = oracle(n, edges, m)-{x % m for x in b}
        self.assertEqual(fb.feasible(n, edges, m, b, fallback=fallback), bool(target))
        if check_witness:
            ans = fb.witness(n, edges, m, b, fallback=fallback)
            if not target:
                self.assertIsNone(ans)
            else:
                self.assertTrue(all(e in edges for e in ans))
                self.assertEqual(sorted(i for i, _, _ in ans), list(range(n)))
                self.assertEqual(sorted(j for _, j, _ in ans), list(range(n)))
                self.assertIn(sum(w for _, _, w in ans) % m, target)

    def test_two_forbidden_all_orders(self):
        rng = random.Random(119)
        for m in range(1, 26):
            for n in range(7):
                for _ in range(6):
                    edges = [(i, j, rng.randrange(-47, 50)) for i, j in product(range(n), repeat=2)
                             for _ in range(1+(rng.random() < .07)) if rng.random() < .60]
                    self.compare(n, edges, m, {rng.randrange(m) for _ in range(rng.randrange(3))})
        # A nontrivial order-3 subgroup inside a much larger cyclic group.
        for k in [1, 2, 10**50]:
            edges = [(i, j, k*int((j-i) % 3 == 1)+i+j) for i, j in product(range(3), repeat=2)]
            self.compare(3, edges, 3*k, {6, 6+k})

    def test_small_assignments(self):
        for m, t in [(5, 2), (11, 3)]:
            for w in product(range(-1, 3), repeat=4):
                edges = [(i//2, i % 2, x) for i, x in enumerate(w)]
                self.compare(2, edges, m, set(range(t)))

    def test_recursive_layers(self):
        rng = random.Random(4201)
        for m, t in [(11, 3), (29, 4), (83, 5), (251, 6)]:
            for n in range(1, 8):
                for _ in range(17):
                    scale = rng.randrange(1, m)
                    shift = rng.randrange(m)
                    b = {(n*shift+scale*k) % m for k in range(t)}
                    edges = [(i, j, shift+scale*int(rng.random() < .26))
                             for i, j in product(range(n), repeat=2)
                             if i == j or rng.random() < .38]
                    self.compare(n, edges, m, b)
        for n in range(3, 7):
            edges = [(i, j, i*17-j+int(i == j)) for i, j in product(range(n), repeat=2)]
            self.compare(n, edges, 1019, oracle(n, edges, 1019))

    def test_small_group_transfer(self):
        # A pure two-by-two component with no nonconstant height on {0,5,10}.
        edges = [(0, 0, 4), (0, 1, 3), (1, 0, 2), (1, 1, -4)]
        self.compare(2, edges, 20, {0, 5, 10})
        self.compare(2, edges, 20, {0, 10, 15})
        with self.assertRaises(fb.ResidualCase) as ctx:
            fb.feasible(2, edges, 25, {0, 5, 10, 15}, fallback=False)
        self.assertEqual(ctx.exception.modulus, 5)
        self.assertFalse(fb.feasible(2, edges, 25, {0, 5, 10, 15}))
        self.assertIsNone(fb.witness(2, edges, 25, {0, 5, 10, 15}))
        rng = random.Random(782)
        for m in range(3, 14):
            for n in range(1, 7):
                for _ in range(8):
                    edges = [(i, j, rng.randrange(m)*5+12*i-j)
                             for i, j in product(range(n), repeat=2)
                             if i == j or rng.random() < .4]
                    b = {11*n*(n-1)//2 + 5*i for i in rng.sample(range(m), min(m, 4))}
                    self.compare(n, edges, 5*m, b, fallback=True)
                    self.compare(n, edges, 5*m, b, fallback="group")

    def test_general_residual(self):
        for q in [5, 6, 7, 8, 10]:
            a = 10**60+51
            for n in [4, 5]:
                edges = [(i, j, a*int(i == j)) for i, j in product(range(n), repeat=2)]
                for goal in range(q):
                    forbidden = {i*a for i in range(q) if i != goal}
                    self.compare(n, edges, q*a, forbidden, fallback="group")

    def test_interval_large_binary_and_wrapping(self):
        rng = random.Random(135)
        for m in [1, 2, 3, 4, 5, 10, 43, 10**90]:
            for n in range(7):
                for _ in range(25):
                    width = rng.randrange((m+2)//3)
                    start = rng.randrange(m)
                    e = [(i, j, rng.randrange(-m, m)) for i, j in product(range(n), repeat=2)
                         if i == j or rng.random() < .4]
                    vals = oracle(n, e, m)
                    self.assertEqual(fb.outside_interval(n, e, m, start, width),
                                     any((x-start) % m > width for x in vals))
        with self.assertRaises(ValueError):
            fb.outside_interval(2, [], 9, 0, 3)

    def test_relations_and_order_bound(self):
        from math import gcd
        for m in range(3, 42):
            for a, b in combinations(range(1, m), 2):
                B = [0, a, b]
                H = fb._height(B, m)
                if H is None:
                    self.assertLessEqual(m//gcd(m, a, b), 9)
                else:
                    self.assertGreater(len(set(H.values())), 1)
                    values = {}
                    for trip in combinations_with_replacement(B, 3):
                        x, y = sum(trip) % m, sum(H[i] for i in trip)
                        self.assertEqual(values.setdefault(x, y), y)

    def test_sparse_hungarian(self):
        rng = random.Random(1412)
        for n in range(1, 7):
            for _ in range(35):
                E = [(i, j, 0, rng.randrange(-90, 81)) for i, j in product(range(n), repeat=2)
                     if rng.random() < .54]
                g = {(i, j): w for i, j, _, w in E}
                truth = min((sum(g[e] for e in enumerate(p)) for p in permutations(range(n))
                             if all(e in g for e in enumerate(p))), default=None)
                sol = fb._opt(n, E)
                if truth is None:
                    self.assertIsNone(sol)
                else:
                    s, u, v = sol
                    self.assertEqual(s, truth)
                    self.assertEqual(s, sum(u)+sum(v))
                    self.assertTrue(all(u[i]+v[j] <= w for i, j, _, w in E))


if __name__ == "__main__":
    unittest.main()
