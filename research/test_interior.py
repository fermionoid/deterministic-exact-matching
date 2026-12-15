"""Small audits of the interior cancellation example."""
from itertools import permutations
from math import factorial
from unittest import TestCase

from interior import Core, build, example
from verify_interior import control, orbits, parity, scores, signed, spectrum


def rank_mod(A, prime):
    B = [list(row) for row in A]
    idx = 0
    for j in range(len(B[0])):
        pivot = next((i for i in range(idx, len(B)) if B[i][j] % prime), None)
        if pivot is None:
            continue
        B[idx], B[pivot] = B[pivot], B[idx]
        scale = pow(B[idx][j], -1, prime)
        for i in range(idx+1, len(B)):
            delta = B[i][j] * scale % prime
            B[i] = [(x-delta*y) % prime for x, y in zip(B[i], B[idx])]
        idx += 1
    return idx


class InteriorTests(TestCase):
    def test_forced_pairs(self):
        b = control(8, 2, 1, 2)
        hit = [0]*3
        for p in permutations(range(8)):
            k = b.count(p)
            if k > 2:
                continue
            hit[k] += 1
            partner = b.partner(p)
            self.assertEqual(b.partner(partner), p)
            self.assertNotEqual(parity(p), parity(partner))
        self.assertTrue(all(hit))
        self.assertEqual(hit, spectrum(b.matrix)[:3])

    def test_power_example(self):
        b = example()
        self.assertEqual([c.exponents(lambda i, j:i*j) for c in b.cores],
                         [(17, 17), (159, 159)])
        self.assertEqual([c.exponents(lambda i, j:i*j*j) for c in b.cores],
                         [(43, 43), (937, 937)])
        self.assertTrue(all(a == b for c in b.cores for a, b in
                            [c.products(lambda i, j:2**(i*j))]))
        p = (1, 2, 0, 3, 9, 4, 6, 8, 5, 7, 11, 10)
        q = b.partner(p)
        self.assertEqual(b.count(p), 1)
        self.assertEqual(p[:5], q[:5])
        self.assertEqual(scores(p), scores(q))

    def test_all_degrees(self):
        b = example()
        counts = spectrum(b.matrix)
        self.assertEqual(sum(counts), factorial(12))
        self.assertTrue(all(counts))
        self.assertEqual(counts[:3], [16, 1408, 38912])
        self.assertEqual(orbits(b, 1), 704)
        for i in (0, 1):
            self.assertFalse(signed(b.matrix, i))
        self.assertEqual(signed(b.matrix, 2)[352, 2588], 1)
        self.assertEqual(spectrum(example(12, 11).matrix), counts[::-1])

    def test_rank_and_minor(self):
        for n, r in [(12, 1), (13, 2), (14, 3), (16, 5), (12, 11)]:
            b = example(n, r)
            for p in (17, 101, 1009):
                A = [[pow(2, i*j, p) * pow(3, i*j*j, p) % p
                      if ch == b.majority else 0 for j, ch in enumerate(row)]
                     for i, row in enumerate(b.matrix)]
                self.assertLessEqual(rank_mod(A, p), n-b.q-2)
            if n == 12:
                self.assertEqual(rank_mod(A, 1009), n-2)
                for i, j in [(0, 2), (4, 7), (0, 0)]:
                    minor = [row[:j]+row[j+1:] for k, row in enumerate(A) if k != i]
                    self.assertLess(rank_mod(minor, 1009), n-1)

    def test_invalid(self):
        cores = example().cores
        with self.assertRaises(ValueError):
            build(12, 1, 2, (cores[0], cores[0]))
        with self.assertRaises(ValueError):
            build(12, 0, 2, cores)
        with self.assertRaises(ValueError):
            Core((0, 1, 2), (0, 1, 2), (0, 1, 2), (1, 2, 0)).validate(3)
        with self.assertRaises(ValueError):
            example().partner((0,)*12)
        with self.assertRaises(ValueError):
            example().partner(range(12))
