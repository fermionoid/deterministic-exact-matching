"""Independent subset enumeration, exact unit tests and structural checks for mod4.py."""
from itertools import permutations, product
from random import Random
import unittest

import mod4


def truth(n, edges):
    rows = [[] for _ in range(n)]
    for u, v, w in edges:
        rows[u].append((v, w))
    states = {(0, 0)}
    for row in rows:
        states = {(s | (1 << v), (total+w) % 4)
                  for s, total in states for v, w in row if not s >> v & 1}
    return {total for _, total in states}


class ModFourTests(unittest.TestCase):
    def check(self, n, edges):
        attainable = truth(n, edges)
        self.assertEqual(mod4.residues(n, iter(edges)), attainable)
        for target in range(-1, 3):
            pm = mod4.find_matching(n, edges, target)
            if target % 4 not in attainable:
                self.assertIsNone(pm)
            else:
                self.assertEqual(sorted(e[0] for e in pm), list(range(n)))
                self.assertEqual(sorted(e[1] for e in pm), list(range(n)))
                self.assertTrue(all(e in edges for e in pm))
                self.assertEqual(sum(e[2] for e in pm) % 4, target % 4)

    def test_boundary(self):
        self.check(0, [])
        self.check(1, [])
        self.check(1, [(0, 0, -1), (0, 0, 3), (0, 0, 4), (0, 0, 10**17+1)])
        self.check(2, [(1, 0, -1), (0, 0, 1)])
        self.check(5, [(i, i, x) for i in range(5) for x in (0, 1)])
        with self.assertRaises(ValueError):
            mod4.feasible(1, [(1, 0, 0)], 0)

    def test_two_vertices(self):
        for colors in product((None, 0, 1, 2, 3), repeat=4):
            self.check(2, [(k//2, k % 2, w) for k, w in enumerate(colors) if w is not None])

    def test_random(self):
        rand = Random(40969)
        for n in range(3, 9):
            for _ in range(75):
                edges = [(i, j, rand.randint(-9, 9)) for i, j in product(range(n), repeat=2)
                         if rand.random() < .29]
                edges.extend((i, i, rand.randrange(4)) for i in range(n))
                if rand.random() < .5:
                    edges.extend((0, 1, w) for w in [0, 1, 5])
                rand.shuffle(edges)
                self.check(n, edges)

    def test_scc_dp_multiple_incoming(self):
        # Three boundary vertices. Every remaining SCC has potential labels.
        rand = Random(17381)
        for _ in range(160):
            n = 9
            rem = {0, 1, 2}
            pi = [rand.randrange(4) for _ in range(n)]
            edges = [(i, i, 0) for i in range(n)]
            for i, j in product(range(n), repeat=2):
                if i in rem or j in rem:
                    if rand.random() < .20:
                        edges.append((i, j, rand.randrange(4)))
                elif i//3 == j//3:
                    if rand.random() < .7:
                        edges.append((i, j, pi[j]-pi[i]))
                elif i < j and rand.random() < .3:
                    edges.append((i, j, rand.randrange(4)))
            adj = mod4._contract(n, edges, edges[:n])
            components, potentials = mod4._analyze(adj, rem)
            self.assertEqual(mod4._block_dp(adj, rem, components, potentials), 2 in truth(n, edges))

    def test_odd_packing(self):
        for n in range(1, 10):
            base = [(i, i, 0) for i in range(n)]
            edges = base + [(i, i, 1) for i in range(n)]
            adj = mod4._contract(n, edges, base)
            self.assertTrue(mod4._large_packing(adj, n))
            self.assertFalse(mod4._large_packing(adj, n+1))
            self.assertFalse(mod4._large_packing(mod4._contract(n, base, base), 1))
        self.assertIsNone(mod4._cutoff(10**100))

    def test_weighted_shortest_odd(self):
        rand = Random(58390)
        for n in range(1, 7):
            for _ in range(25):
                base = [(i, i, 0) for i in range(n)]
                edges = [(i, j, rand.randrange(4)) for i, j in product(range(n), repeat=2)
                         if rand.random() < .47]
                costs = [rand.randrange(1, 10000) for _ in range(n)]
                labels = {(i, j): w for i, j, w in edges}
                best = None
                for k in range(1, n+1):
                    for seq in permutations(range(n), k):
                        pairs = list(zip(seq, seq[1:] + seq[:1]))
                        if all(e in labels for e in pairs) and sum(labels[e] for e in pairs) % 2:
                            d = sum(costs[i] for i in seq)
                            best = d if best is None else min(best, d)
                cycle = mod4._shortest_odd(mod4._contract(n, edges, base), costs)
                if best is None:
                    self.assertIsNone(cycle)
                else:
                    self.assertEqual(sum(costs[i] for i, _, _ in cycle), best)
                    self.assertEqual(sum(w for _, _, w in cycle) % 2, 1)
                    self.assertTrue(all(u[1] == v[0] for u, v in zip(cycle, cycle[1:] + cycle[:1])))


if __name__ == "__main__":
    unittest.main()
