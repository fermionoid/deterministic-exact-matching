"""Regressions for the affine endpoint solver and exact integer cuts."""
from fractions import Fraction as F
from itertools import combinations, product
from unittest import TestCase

from integer_sections import (dot, eye, image, integer_map, matvec, reduced_basis,
                              slice_map, solve, times, transpose, unimodular)
from profiles import Profiles, TwinGraph, red_types, ring, thick_ring
from verify_profiles import exact_counts, witness


class IntegerSections(TestCase):
    def test_gcd(self):
        for a in ((-8, -3, 6), (0, 0, 15), (7, -49, 0), (-63, 14, 35)):
            g, cols = unimodular(a)
            self.assertEqual(tuple(dot(a, col) for col in cols), (g, 0, 0))
            (x,y,z), (r,s,t), (h,i,j) = cols
            self.assertEqual(abs(x*(s*j-i*t)-y*(r*j-h*t)+z*(r*i-h*s)), 1)

    def test_overlapping_congruences(self):
        c = (0, 0, F(5, 6), F(1, 3))
        A = ((1, 0), (0, 1), (F(1, 6), F(1, 3)), (F(2, 3), F(1, 3)))
        b, M = integer_map(c, A, 2)
        W = transpose(M)
        self.assertEqual(abs(W[0][0]*W[1][1]-W[0][1]*W[1][0]), 6)
        from integer_sections import inverse
        inv = inverse(M[:2])
        for x, y in product(range(-7, 8), repeat=2):
            w = matvec(inv, (x-b[0], y-b[1]))
            self.assertEqual(all(v.denominator == 1 for v in w), (x+2*y+5) % 6 == 0)
            self.assertEqual(image(b, M, w), image(c, A, (x, y)))
        self.assertIsNone(integer_map((0,F(1,2)), ((1,), (F(2,3),)), 1))

    def test_target_slice(self):
        data = slice_map((5, 0, 0), ((-2, 1, 0), (-1, 0, 1)), 3)
        c, A, piv = data
        self.assertEqual(len(piv), 1)
        self.assertEqual(sum(c), 3)
        self.assertEqual(sum(image(c, A, (901,))), 3)
        self.assertIsNone(slice_map((1,2), ((1,-1),), 4))
        self.assertIsNone(integer_map((F(2,3),), ((),), 0))

    def test_lll(self):
        big = 2**90+1
        B, T, stars, norm = reduced_basis(((big, 1), (big+1, 1)))
        self.assertEqual(norm, (1, 1))
        for col, v in zip(B, T):
            self.assertEqual(col, matvec(((big, big+1), (1, 1)), v))
        self.assertEqual(dot(stars[0], stars[1]), 0)

    def test_separation(self):
        box = [(times(z, e), 100) for e in eye(2) for z in (1,-1)]
        stats = {}
        target = (79, -91)
        def oracle(v):
            for u in eye(2):
                if dot(u, v) < dot(u, target):
                    return times(-1, u), -dot(u, target)
                if dot(u, v) > dot(u, target):
                    return u, dot(u, target)
        self.assertEqual(solve(2, box, oracle, stats), target)
        self.assertGreater(stats["cuts"], 0)
        self.assertIsNone(solve(2, box+[((2, 4), 3), ((-2, -4), -3)], lambda x: None))
        self.assertIsNone(solve(2, box, lambda x: ((0, 0), -1)))
        with self.assertRaises(ValueError):
            solve(2, box, lambda x: ((0, 0), 1))

    def test_lattice_width(self):
        # Narrow in a direction far from the coordinate axes.
        a = (317, 509)
        box = [(times(z, e), 130) for e in eye(2) for z in (1,-1)]
        region = box+[(times(4, a), 3), (times(-4, a), -1)]
        self.assertIsNone(solve(2, region, lambda z: None))
        z = solve(2, box+[(a, 1), (times(-1, a), -1)], lambda z: None)
        self.assertEqual(dot(a, z), 1)


class ProfilesTests(TestCase):
    def test_ring(self):
        n, E = ring(8)
        model = Profiles(n, E)
        self.assertEqual(len(model.types), 8)
        self.assertEqual(len(model.span[1]), 1)
        for k in range(9):
            answer = model.find(k, 0)
            self.assertEqual(answer.dimension, 0)
            self.assertEqual(answer.yes, k in (0,8))
            if answer.yes:
                witness(n, E, k, answer.witness)
        self.assertEqual(model.find(4).stats["profiles"], 1)

    def test_high_connectivity(self):
        import networkx as nx
        n, E = thick_ring(4, 3)
        g = nx.Graph()
        g.add_edges_from((a,b) for a,b,_ in E)
        self.assertGreaterEqual(nx.node_connectivity(g), 3)
        solver = Profiles(n, E)
        self.assertEqual(len(solver.span[1]), 1)
        gap = solver.find(6, 0)
        self.assertFalse(gap.yes)
        self.assertEqual(gap.stats["profiles"], 0)
        for k in (0, 4, 8, 12):
            witness(n, E, k, solver.find(k, 0).witness)

    def test_true_false_twins(self):
        red = [(0,1),(1,2),(0,2),(3,4),(3,5)]
        types, edges = red_types(7,red)
        self.assertEqual(types, ((0,1,2), (3,), (4,5)))
        self.assertEqual(edges, ((0,0), (1,2)))
        E = [(a,b,1) for a,b in red]+[(0,4,0),(1,3,0),(2,5,0)]
        s = Profiles(6,E)
        exact = exact_counts(6,E)
        for k in range(4):
            self.assertEqual(s.find(k).yes, k in exact)

    def test_overlapping_types(self):
        types = ((0,1,2),(1,2,3),(0,2,3))
        links = ((0,1),(1,2),(0,0))
        E = [(a,b,r) for a,b in combinations(range(4),2) for r in range(2)]
        p = Profiles(4,E,types,links)
        for k in range(3):
            result = p.find(k)
            self.assertTrue(result.yes)
            witness(4,E,k,result.witness)

    def test_zero_and_vanishing(self):
        G = TwinGraph(2, (), ((0,1),(),(0,)), ((0,1),(1,1),(1,2)))
        for y in ((1,2,1),(0,2,3),(3,1,1),(0,0,0)):
            D, a, _ = G.support(y)
            for w in product(*[range(i%2, 5, 2) for i in y]):
                E, _, _ = G.support(w)
                self.assertGreaterEqual(E, D+dot(a,w)-dot(a,y))

    def test_parallel_and_small(self):
        for n, E, k, value in ((0, [], 0, True),(1,[],0,False),(2,[],0,False),
                                (2,[(0,1,0)],0,True),(2,[(0,1,0)],1,False),
                                (2,[(0,1,1),(1,0,0),(0,1,1)],1,True)):
            answer = Profiles(n,E).find(k)
            self.assertEqual(answer.yes, value)
            if value:
                witness(n,E,k,answer.witness)

    def test_cap(self):
        E = [(i,j,int(i^1 == j)) for i,j in combinations(range(8),2)]
        model = Profiles(8,E)
        r = model.find(3, 2)
        self.assertIsNone(r.yes)
        self.assertEqual(r.dimension, 3)
        self.assertFalse(model.find(3).yes)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            Profiles(4,[(0,0,1)])
        with self.assertRaises(ValueError):
            Profiles(4,[],((0,1),),((0,0),))
        with self.assertRaises(ValueError):
            Profiles(4,[],((0,3),),((0,2),))
        with self.assertRaises(ValueError):
            Profiles(2,[(0,1,1)],((0,),),())
