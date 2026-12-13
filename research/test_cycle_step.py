"""Cross-checks against exhaustive enumeration, independent of NetworkX's search."""

import itertools
import random
import unittest

from cycle_step import (additive_blocks, exact, increments, interpolate,
                        replace_block, weight)
from verify_affine import GRAPH


def brute(n, edges):
    def extend(free, chosen):
        if not free:
            yield frozenset(chosen)
            return
        first = min(free)
        for edge in edges:
            u, v, _ = edge
            if u == first and u < v and v in free:
                yield from extend(free - {u, v}, chosen + [edge])

    return list(extend(set(range(n)), []))


def spectrum_and_changes(solutions):
    # A difference consisting of exactly one cycle has connected support.
    # Tiny examples allow direct independent enumeration of the pairs.
    gains = set()
    for a, b in itertools.combinations(solutions, 2):
        d = abs(weight(a) - weight(b))
        if d in gains or d == 0:
            continue
        diff = a ^ b
        seen = {next(iter(diff))[0]}
        while True:
            prev = len(seen)
            for i, j, _ in diff:
                if i in seen or j in seen:
                    seen.update((i, j))
            if len(seen) == prev:
                break
        if all(i in seen for i, j, _ in diff):
            gains.add(d)
    return set(map(weight, solutions)), gains or {1}


def square_blocks(num):
    return [
        (4 * i + x, 4 * i + y, c)
        for i in range(num)
        for x, y, c in ((0, 1, 0), (2, 3, 0), (0, 3, 1), (1, 2, 1))
    ]


def scaled_k4s(scales):
    """Each K4 has three matchings with relative weights 0, q, 2q."""
    n = len(scales) * 4
    edges = []
    for i, scale in enumerate(scales):
        for u, v, c in square_blocks(1) + [(0, 2, 1), (1, 3, 0)]:
            u, v = u + 4 * i, v + 4 * i
            if not c:
                edges.append((u, v, 0))
                continue
            path = [u] + list(range(n, n + 2 * scale - 2)) + [v]
            n += 2 * scale - 2
            for j, (x, y) in enumerate(zip(path, path[1:])):
                edges.append((min(x, y), max(x, y), int(j % 2 == 0)))
    return n, edges


class ExactMatchTest(unittest.TestCase):
    def compare(self, n, edges):
        solutions = brute(n, edges)
        spectrum, gains = spectrum_and_changes(solutions)
        for r in range(n // 2 + 1):
            for promise in (None, gains):
                got = exact(n, edges, r, gains=promise)
                self.assertEqual(got is not None, r in spectrum, (n, edges, r, promise))
                if got is not None:
                    self.assertIn(got, solutions)
                    self.assertEqual(weight(got), r)

    def test_tiny(self):
        for n in range(5):
            pairs = list(itertools.combinations(range(n), 2))
            for states in itertools.product((-1, 0, 1), repeat=len(pairs)):
                self.compare(n, [(u, v, c) for (u, v), c in zip(pairs, states) if c >= 0])
        self.compare(2, [(0, 1, 1), (0, 1, 0)])
        self.assertEqual(exact(2, [(1, 0, 0), (0, 1, 0), (1, 1, 1)], 0), {(0, 1, 0)})
        self.assertIsNone(exact(4, [], -1))

    def test_seeded_general(self):
        rng = random.Random(20261214)
        for n in (6, 8, 10):
            for _ in range(100):
                p = rng.uniform(0.15, 0.7)
                edges = [(i, j, rng.randrange(2))
                         for i, j in itertools.combinations(range(n), 2) if rng.random() < p]
                self.compare(n, edges)

    def test_affine_failure_solved(self):
        edges = [(i, j + 11, int(c == "R")) for i, row in enumerate(GRAPH)
                 for j, c in enumerate(row) if c != "."]
        got = exact(22, edges, 2)
        self.assertTrue(got.issubset(edges))
        self.assertEqual({i for e in got for i in e[:2]}, set(range(22)))
        self.assertEqual((len(got), weight(got)), (11, 2))

    def test_periodic_holes(self):
        self.assertIsNone(exact(48, square_blocks(12), 11, gains={1, 2}))
        self.assertEqual(weight(exact(48, square_blocks(12), 14, gains={1, 2})), 14)
        # The K4 block's three perfect matchings have costs 0, 1, 2.
        # Only 0 and 2 are visible in the initial extreme pair.
        edges = square_blocks(9) + [(0, 2, 1), (1, 3, 0)]
        got = exact(36, edges, 9, gains={1, 2})
        self.assertEqual(weight(got), 9)
        self.assertTrue({(0, 2, 1), (1, 3, 0)} <= got)

    def test_independent_flips(self):
        a = frozenset(e for e in square_blocks(5) if not e[2])
        b = frozenset(e for e in square_blocks(5) if e[2])
        self.assertEqual([d for d, _ in increments(a, b)], [2] * 5)
        self.assertEqual(weight(interpolate(b, a, 6)), 6)
        self.assertIsNone(interpolate(a, b, 5))

    def test_nontrivial_blocks(self):
        n, edges = scaled_k4s([1, 5])
        solutions = brute(n, edges)
        spectrum, gains = spectrum_and_changes(solutions)
        self.assertEqual(spectrum, {0, 1, 2, 5, 6, 7, 10, 11, 12})
        self.assertEqual(gains, {1, 2, 5, 10})
        self.assertEqual(additive_blocks(gains), ({1, 2}, {5, 10}))
        for x in solutions:
            for y in solutions:
                z = replace_block(x, y, {5, 10})
                self.assertIn(z, solutions)
                self.assertEqual(weight(z), weight(x) % 5 + 5 * (weight(y) // 5))
        for r in range(13):
            found = exact(n, edges, r, gains)
            self.assertEqual(found is not None, r in spectrum)
            if found is not None:
                self.assertIn(found, solutions)
                self.assertEqual(weight(found), r)

    def test_sum_free(self):
        self.assertEqual(len(additive_blocks({1, 3, 5, 7})), 4)
        self.assertEqual(len(additive_blocks({3, 5, 8})), 1)
        # Disjoint alternating cycles. The promised set allows extra odd gains.
        n, edges = 0, []
        for d in (3, 5, 7, 11, 13):
            for i in range(2 * d):
                u, v = n + i, n + ((i + 1) % (2 * d))
                edges.append((min(u, v), max(u, v), i % 2))
            n += 2 * d
        reachable = set(map(weight, brute(n, edges)))
        for r in range(n // 2 + 1):
            found = exact(n, edges, r, range(1, n // 2 + 1, 2))
            self.assertEqual(found is not None, r in reachable)
            if found is not None:
                self.assertEqual(weight(found), r)

    def test_grouping_lemma(self):
        # Truncated enumeration of arbitrary multiplicities, no graphs involved.
        for D in range(2, 8):
            margin = D * (D - 1)
            for counts in itertools.product(range(D + 1), repeat=D):
                if max(counts) < D - 1:
                    continue
                total = sum(d * m for d, m in enumerate(counts, 1))
                bits = 1
                for d, m in enumerate(counts, 1):
                    for _ in range(m):
                        bits |= bits << d
                for d, m in enumerate(counts, 1):
                    if m >= D - 1:
                        for x in range(0, total - margin + 1, d):
                            if not ((bits >> x) & 1):
                                self.fail((D, counts, d, x))


if __name__ == "__main__":
    unittest.main()
