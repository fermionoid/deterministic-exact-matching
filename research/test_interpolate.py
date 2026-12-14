"""Regression checks for both the combinatorial and algebraic computations."""
import itertools
from math import factorial
from pathlib import Path
import random
import unittest

from affine_family import A, B, CORE, expanded, family, sizes
from interpolate import check_file, coefficients, count_and_witness, determinant, polynomial
from verify_affine import matchings, weighted_sum
from verify_interpolation import expand_enough


class InterpolationTests(unittest.TestCase):
    def test_elimination(self):
        self.assertEqual(determinant([]), 1)
        self.assertEqual(determinant([[7]]), 7)
        self.assertEqual(determinant([[0, 2], [1, 7]]), -2)
        self.assertEqual(determinant([[2, 4, 7], [1, 2, 0], [0, 3, 1]]), 21)
        self.assertEqual(determinant([[0, 1], [0, 2]]), 0)

    def test_differences(self):
        self.assertEqual(coefficients([5-3*x+x**4 for x in range(7)]),
                         [5, -3, 0, 0, 1, 0, 0])
        with self.assertRaises(ArithmeticError):
            coefficients([0, 0, 1])

    def compare(self, rows):
        n = len(rows)
        for r in range(n+1):
            perms = list(matchings(rows, r))
            self.assertEqual(count_and_witness(rows, r),
                             (len(perms), perms[0] if perms else None))
            self.assertEqual(polynomial(rows, r), weighted_sum(perms, range(n)))

    def test_small_arrays(self):
        self.compare(())
        for n in (1, 2):
            for v in itertools.product("BR.", repeat=n*n):
                self.compare(["".join(v[i:i+n]) for i in range(0, n*n, n)])

    def test_larger_arrays(self):
        rng = random.Random(7957)
        for n in (3, 4, 5):
            for _ in range(12):
                self.compare(["".join(rng.choices("BBRR.", k=n)) for _ in range(n)])

    def test_bad_input(self):
        for graph, r in [(("...",), 1), (("?",), 0), ("B", 1), (("R",), 2), (("B",), True)]:
            for f in (polynomial, count_and_witness):
                with self.assertRaises(ValueError):
                    f(graph, r)

    def test_seven(self):
        one, two = check_file(Path(__file__).with_name("seven.json"))
        self.assertEqual(one["count"], 8)
        self.assertEqual(one["coefficients"], [0]*22)
        self.assertEqual(one["witness"], (4, 0, 3, 1, 2, 5, 6))
        self.assertEqual(two["count"], 8)
        self.assertEqual(two["at_t_1"], -4345502515200)

    def test_certificate(self):
        a = [CORE[i][2:] for i in A]
        b = [CORE[i][:2] for i in B]
        # Compare the determinant factors at 11 points (degree at most 10).
        for r, offset, count in [(0, 3, 2), (1, 1, 6)]:
            perms = list(matchings(a, r))
            self.assertEqual(len(perms), count)
            poly = weighted_sum(perms, A)
            for t in range(11):
                c = -4*t*t*(t+2)*(t+4)*(t+5)**4
                self.assertEqual(sum(x*t**j for j, x in enumerate(poly)), c*(t+offset))
        self.assertEqual(weighted_sum(matchings(b, 0), B), [3, 1])
        self.assertEqual(weighted_sum(matchings(b, 1), B), [-1, -1])

    def test_two_families(self):
        for make, n, r, count in [(family, 8, 4, 8), (family, 9, 6, 16),
                                  (expanded, 11, 5, 8*factorial(4)),
                                  (expanded, 13, 7, 8*factorial(5))]:
            g = make(n, r)
            d = 2 if make == family else (n-1)//4
            self.assertTrue(expand_enough(g, d) and expand_enough(tuple(zip(*g)), d))
            self.assertEqual(count_and_witness(g, r)[0], count)
            self.assertFalse(any(polynomial(g, r)))
        for n in range(11, 101):
            u, v, w = sizes(n)
            self.assertEqual(u+v+w, n)
            self.assertGreaterEqual(min(u, v, w), (n-1)//4)
            self.assertGreaterEqual(w, n//2-1)

    def test_parameters(self):
        for make, minimum in [(family, 7), (expanded, 11)]:
            for n, r in [(minimum-1, 1), (12, 0), (13, 13), (12, 1.0)]:
                with self.assertRaises(ValueError):
                    make(n, r)


if __name__ == "__main__":
    unittest.main()
