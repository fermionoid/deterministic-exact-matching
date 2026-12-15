"""Small checks of the even-cycle argument, not a proof of its asymptotics."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, combinations
from math import comb, factorial
from random import Random
from unittest import TestCase

from birkhoff import (balanced_cycle, ballot, cancel_board, character, diagrams,
                      finite_weights, first_row, limit_contribution, one_cycle,
                      run_counts, tableaux, term, test_by_runs, transpose, weight)
from verify_affine import sign


def target_counts(graph, target):
    """Enumerate the entire signed bivariate exponent histogram by subsets."""
    n = len(graph)
    entries = {(0, 0, 0, 0): (1, 1)}
    for i in range(n):
        nxt = {}
        for (v, t, x, y), (unsigned, signed) in entries.items():
            for j, e in enumerate(graph[i]):
                if e == "." or v >> j & 1:
                    continue
                b = t+(e == "R")
                if not b <= target <= b+n-i-1:
                    continue
                k = v | (1 << j), b, x+i*j, y+i*j*j
                a, c = nxt.get(k, (0, 0))
                nxt[k] = a+unsigned, c+(-1)**((v >> (j+1)).bit_count())*signed
        entries = nxt
    return sum(v[0] for v in entries.values()), all(v[1] == 0 for v in entries.values())


def score(p):
    return sum(i*j for i, j in enumerate(p)), sum(i*j*j for i, j in enumerate(p))


def moments(table):
    n = len(table)
    perms = list(permutations(range(n)))
    values = {a: sum(table[i][j] for i, j in enumerate(a)) for a in perms}
    buckets = defaultdict(list)
    for p in perms:
        buckets[values[p]].append(p)
    collisions = sum(len(v)**2 for v in buckets.values())
    direct = Counter()
    for group in buckets.values():
        for a in group:
            for b in group:
                k = sum(i == j for i, j in zip(a, b))
                for j in range(k+1):
                    f = comb(k, j)*factorial(j)
                    direct[j, 1] += f
                    direct[j, -1] += f*sign(a)*sign(b)
    for m in range(n+1):
        by_rest = Counter()
        for I in combinations(range(n), n-m):
            for J in combinations(range(n), n-m):
                for eps in (-1, 1):
                    packet = Counter()
                    for perm in permutations(range(n-m)):
                        height = sum(table[I[i]][J[j]] for i, j in enumerate(perm))
                        packet[height] += 1 if eps == 1 else sign(perm)
                    total = sum(x*x for x in packet.values())
                    if eps == -1:
                        assert total <= (n-m)**(n-m)
                    by_rest[eps] += total
        for eps in (-1, 1):
            # For a fixed ordered set of m positions and assigned images
            # each matrix of size n-m occurs (m!)^2 times.
            assert direct[m, eps] == by_rest[eps]*factorial(m)**2
    return Fraction(collisions, factorial(n)**2)


class BirkhoffTests(TestCase):
    def test_cycle(self):
        p, q = (0, 2, 4, 1, 3), (1, 0, 4, 3, 2)
        self.assertEqual(one_cycle(p, q), (0, 3, 4, 1))
        self.assertEqual(sign(p)*sign(q), -1)
        self.assertEqual(score(p), score(q))
        self.assertEqual(score(p), (25, 75))
        self.assertFalse(one_cycle(range(4), (1, 0, 3, 2)))

    def test_board(self):
        table = [[(i*j, i*j*j) for j in range(5)] for i in range(5)]
        p, q, _ = balanced_cycle(table)
        for n in range(5, 11):
            for k in {n-5, 5}:
                for full in (True, False):
                    G = cancel_board(p, q, n, k, full=full)
                    count, zero = target_counts(G, k)
                    self.assertTrue(zero)
                    self.assertEqual(count, 2*factorial(n-5) if full else 2)
                    for a in range(1, n+1):
                        for I in combinations(range(n), a):
                            seen = {j for i in I for j in range(n) if G[i][j] != "."}
                            self.assertGreaterEqual(len(seen), min(n, a+5))

    def test_six_row_control(self):
        board = ("BBRRRR", "BRBRRR", "RRRRBR", "RBRBRR", "RRBBRR", "RRRRRR")
        changed = ("BRRRRR",) + board[1:]
        for graph, solutions in ((board, 2), (changed, 1)):
            hits = [p for p in permutations(range(6))
                    if sum(graph[i][j] == "R" for i, j in enumerate(p)) == 1]
            self.assertEqual(len(hits), solutions)
            self.assertEqual({score(p) for p in hits}, {(50, 200)})
            self.assertEqual(sum(sign(p) for p in hits), solutions-2)
            self.assertEqual(target_counts(graph, 1), (solutions, solutions == 2))

    def test_hadamard(self):
        rng = Random(716)
        for n in (3, 4, 5, 6):
            for _ in range(2):
                table = [[rng.randrange(-3, 4) for _ in range(n)] for _ in range(n)]
                self.assertTrue(0 < moments(table) <= 1)

    def test_first_row_and_fold(self):
        for n in range(1, 11):
            for lam in diagrams(n):
                for c in range(1, n+1):
                    self.assertEqual(term(lam, c, 0), first_row(lam, c))
                    self.assertEqual(character(lam, c), (-1)**(c-1)*character(transpose(lam), c))

    def test_initial_run(self):
        for n in range(2, 12):
            for shape in diagrams(n):
                p = run_counts(shape)
                self.assertEqual(sum(p), tableaux(shape))
                for h in range(1, len(p)-2):
                    self.assertGreaterEqual(p[h], p[h+1])
                self.assertGreaterEqual(limit_contribution(shape), 0)

    def test_weights(self):
        for j in range(21):
            # Independent finite sum, with a direct tail bound from a
            # geometric series after the last even index.
            direct = sum(Fraction(l*comb(l, j), 2**l) for l in range(2, 402, 2))
            self.assertTrue(0 <= weight(j)-direct < Fraction(1, 10**70))

    def test_taper(self):
        for n in range(4, 17):
            beta, q = finite_weights(n, n-1)
            for lam in diagrams(n):
                observed = sum(v*term(lam, n-l, 0) for l, v in beta.items())
                self.assertEqual(observed, test_by_runs(lam[1:], q))
                for m in range(n):
                    self.assertLessEqual(ballot(lam, m), tableaux(lam, (n-m,)))

    def test_parity(self):
        self.assertIsNone(balanced_cycle([[1, 0], [0, 1]]))
        with self.assertRaises(ValueError):
            cancel_board((0, 1, 2), (1, 2, 0), 4, 1)
        with self.assertRaises(ValueError):
            balanced_cycle([[1, 2], [2]])
