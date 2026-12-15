"""Small cases for the phase and path argument."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial
from unittest import TestCase

from phase import (character_grid, collision, convolve, density_update, evaluate,
                   lift_cycle, matching_counts, overlap, path_grid, phase)
from verify_phase import constants, cycle_types, fourier_checks


class PhaseTests(TestCase):
    def test_constants(self):
        constants()
        for j in range(601):
            self.assertLessEqual(comb(j, j//2)**2*(j+1), 4**j)

    def test_measure(self):
        self.assertEqual(cycle_types(), {0: 4, 6: 8})
        self.assertEqual(fourier_checks(), {(4,): F(1, 12), (3, 1): F(1, 3),
                                            (2, 2): F(1, 6), (2, 1, 1): F(1, 3),
                                            (1, 1, 1, 1): F(1, 12)})

    def test_all_signs(self):
        # Direct monomial enumeration on all 3x3 sign boards, including
        # collisions computed by parity as a two-element group.
        for vals in product((0, 1), repeat=9):
            labels = tuple(vals[3*i:3*i+3] for i in range(3))
            grid = character_grid(labels, 1)
            coeffs = [0]*4
            for c in range(4):
                for I in combinations(range(3), c):
                    for U in permutations(range(3), c):
                        coeffs[c] += (-1)**sum(labels[i][j] for i, j in zip(I, U))
            self.assertEqual(tuple(coeffs), matching_counts(grid))
            self.assertEqual(2*collision(labels), coeffs[-1]**2+factorial(3)**2)

    def test_partition_function(self):
        self.assertEqual(evaluate((), F(2, 5)), 1)
        self.assertEqual(matching_counts(((1, 1), (1, 1))), (1, 4, 2))
        self.assertEqual(matching_counts(((0, 1), (1, -1))), (1, 1, 1))
        self.assertEqual(character_grid(((1, None),), 1), ((-1, 0),))
        self.assertEqual(collision(((0, None), (1, 0))), 1)

    def test_density(self):
        S = (1, 2, 3)
        _, coeff, q = density_update(4, [0], S, F(1))
        self.assertEqual(sum(q), 1)
        self.assertGreaterEqual(min(coeff), 0)
        old = q
        for _ in range(5):
            new = convolve(old, old)
            for s in S:
                self.assertGreaterEqual(overlap(new, s), overlap(old, s))
            old = new
        self.assertGreater(overlap(old, 1), F(999, 1000))
        self.assertEqual(phase(3, 3), 1)
        self.assertEqual(phase(1, 3), -1)
        with self.assertRaises(ValueError):
            density_update(4, [0, 1], (1,), F(1, 4))
        with self.assertRaises(ValueError):
            density_update(3, [0], (1,), F(1, 4))

    def test_reuse_a_leaf(self):
        base = tuple(range(2))
        pairs = (((2, 2), (3, 3)), ((4, 4), (5, 5)))
        a = ((0, 0), (0, 1))
        full = [[i*j for j in range(6)] for i in range(6)]
        grid = path_grid(full, base, base, pairs, a)
        cycle = lift_cycle(base, base, base, base, pairs, a)
        self.assertEqual(len(cycle), 8)
        self.assertEqual(sum(full[i][j]*s for i, j, s in cycle),
                         grid[0][0]-grid[0][1]+grid[1][1]-grid[1][0])
        self.assertNotIn(0, {i for i, j, s in cycle})
        with self.assertRaises(ValueError):
            path_grid(full, base, base, (pairs[0], pairs[0]), a)
        with self.assertRaises(ValueError):
            lift_cycle(base, base, base, base, pairs, ((0, 0), (None, 1)))
