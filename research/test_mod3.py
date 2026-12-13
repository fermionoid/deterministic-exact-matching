"""Tests for the mod-3 decision, witness and intermediate port tables."""
import random
import unittest
from itertools import permutations, product
import mod3


def truth(n, edges):
    """Independent subset DP with Python sets, permits repeated labels."""
    by_row = [[] for _ in range(n)]
    for a, b, w in edges:
        by_row[a].append((b, w))
    states = {(0, 0)}
    for choices in by_row:
        states = {(used | 1 << j, (total+w) % 3)
                  for used, total in states for j, w in choices
                  if not used >> j & 1}
    return {t for _, t in states}


def port_truth(n, edges):
    table = {}
    for a, j, _ in edges:
        if a == 0 and j not in table:
            table[j] = truth(n-1, [(i-1, b-(b > j), w) for i, b, w in edges
                                   if i and b != j])
    return table


class ResidueTests(unittest.TestCase):
    def check_case(self, n, edges, witness=True):
        attainable = truth(n, edges)
        self.assertEqual(mod3.residues(n, edges), attainable)
        g = mod3._input(n, edges)
        p = mod3._matching(n, g)
        if p and len(mod3._components(mod3._directed(n, g, p))) == 1:
            expected = port_truth(n, edges)
            result = mod3._ports(n, g)
            if result is None:
                self.assertIn({0, 1, 2}, expected.values())
            else:
                decoded = {j: set(mod3.VALUES[w]) for j, w in result.items()}
                self.assertEqual(decoded, expected)
        if witness:
            for r in range(3):
                m = mod3.find_matching(n, edges, r)
                if r not in attainable:
                    self.assertIsNone(m)
                    continue
                self.assertTrue(all(e in edges for e in m))
                self.assertEqual(sorted(a for a, b, w in m), list(range(n)))
                self.assertEqual(sorted(b for a, b, w in m), list(range(n)))
                self.assertEqual(sum(w for a, b, w in m) % 3, r)

    def test_empty_infeasible_and_multiedges(self):
        self.check_case(0, [])
        self.check_case(3, [(0, 0, -1), (1, 0, 12), (2, 1, 5)])
        self.check_case(1, [(0, 0, 1000), (0, 0, -1000), (0, 0, 0)])
        self.check_case(4, [(i, j, k) for i, j in product(range(4), repeat=2)
                            for k in ([0, 1] if i == 3 else [0])])
        with self.assertRaises(ValueError):
            mod3.residues(2, [(2, 1, 0)])

    def test_exceptional_sign_and_odd_subdivision(self):
        # A K33 labeling with values 0 and 1 according to permutation parity.
        edges = [(i, j, (j-i == 1) + (j-i == -2)) for i, j in product(range(3), repeat=2)]
        for p in permutations(range(3)):
            inv = sum(a > b for i, a in enumerate(p) for b in p[i+1:])
            self.assertEqual(sum(int((j-i) % 3 == 1) for i, j in enumerate(p)) % 3,
                             inv % 2)
        self.assertEqual(mod3.residues(3, edges), {0, 1})
        self.check_case(3, edges)
        for n in range(4, 12):
            a, b, w = edges.pop(0)
            x = n-1
            edges.extend([(a, x, w+2), (x, x, 3), (x, b, 1)])
            self.assertEqual(mod3.residues(n, edges), {0, 1})
            self.check_case(n, edges)

    def test_all_two_by_two_with_parallel_options(self):
        for masks in product(range(8), repeat=4):
            edges = [(t//2, t % 2, w) for t, mask in enumerate(masks)
                     for w in range(3) if mask >> w & 1]
            self.check_case(2, edges, witness=False)

    def test_random_general(self):
        rng = random.Random(3024)
        for n in range(1, 10):
            for rep in range(140):
                prob = rng.uniform(.10, .90)
                edges = [(i, j, rng.randrange(-12, 13))
                         for i, j in product(range(n), repeat=2)
                         if rng.random() < prob or (rep % 2 and i == j)]
                if rep % 3 == 0:
                    edges.extend([(i, j, w-1) for i, j, w in edges if rng.random() < .25])
                self.check_case(n, edges, witness=(rep < 12))

    def test_cuts_and_relabeling(self):
        rng = random.Random(303030)
        for n in range(4, 13):
            for rep in range(36):
                k = rng.randrange(1, n-1)
                pu = rng.sample(range(n), n)
                pv = rng.sample(range(n), n)
                # A tight cut, each side complete, with randomly weighted links.
                edges = [(pu[i], pv[j], rng.randrange(-5, 6) if rep % 3 else 0)
                         for i, j in product(range(n), repeat=2)
                         if i >= k or j <= k]
                if rep % 3 == 0:
                    edges.extend((pu[k], pv[j], 1) for j in range(k+1))
                self.check_case(n, edges, witness=(rep < 3))

    def test_dense_star_and_missing_integer(self):
        for n in (4, 5, 11):
            edges = [(i, j, 8*i-4*j+(j == n-1 and i % 2 == 1))
                     for i, j in product(range(n), repeat=2)]
            self.check_case(n, edges)
        edges = [(i, i, 0) for i in range(4)] + [(i, (i+1) % 4, 1) for i in range(4)]
        self.assertEqual(mod3.residues(4, edges), {0, 1})
        self.assertEqual(sum(e[2] for e in mod3.find_matching(4, edges, 1)), 4)


if __name__ == "__main__":
    unittest.main()
