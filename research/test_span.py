"""Small unit checks for the bounded-span algorithm and weight compression."""
from itertools import permutations, product
from unittest import TestCase

from few_totals import compressed, samples, spectrum
from span_flow import assignment, linkage
from span_matching import SpanMatcher
from verify_span import chain, check_witness, recombination, two_sources


class SpanTests(TestCase):
    def test_empty_and_unmatched(self):
        self.assertEqual(SpanMatcher(0, ()).spectrum(), {0: ()})
        self.assertEqual(spectrum(0, ()), {0: ()})
        self.assertEqual(spectrum(3, [(0,0,1),(1,0,1)]), {})
        self.assertIsNone(SpanMatcher(1, ()).find(1))
        with self.assertRaises(ValueError):
            SpanMatcher(2, [(0,2,1)])

    def test_parallel(self):
        w = 10**60
        E = [(0,0,b) for b in (-w, w, 19, 19)]
        self.assertEqual(set(spectrum(1, E)), {-w, w, 19})
        self.assertEqual(set(SpanMatcher(1, E).spectrum()), {-w, w, 19})
        self.assertLessEqual(compressed(1, E).width, 8)

    def test_gap(self):
        E = [(i,i,0) for i in range(4)]+[(i,(i+1) % 4,int(i != 2)) for i in range(4)]
        s = SpanMatcher(4, E)
        self.assertEqual(s.width, 3)
        self.assertEqual(set(s.spectrum()), {0,3})
        self.assertIsNone(s.find(2))
        self.assertIsNone(s.find(-1))

    def test_duals(self):
        grid = ((2,-3,6), (0,-1,3), (5,7,-2))
        E = [(i,j,grid[i][j]) for i,j in product(range(3),repeat=2)]
        values = {sum(grid[i][j] for i,j in enumerate(p)) for p in permutations(range(3))}
        for sign in (1, -1):
            d = assignment(3, E, sign)
            self.assertEqual(d.value, min(sign*k for k in values))
            self.assertEqual(d.value, sum(d.rows)+sum(d.cols))
            self.assertTrue(all(d.rows[i]+d.cols[j] <= sign*w for i,j,w in E))
        self.assertEqual(set(SpanMatcher(3,E).spectrum()), values)

    def test_fixed_height_shifts(self):
        offsets = (10**61, -9, 4)
        shifts = (8, 7, -10**61)
        E = [(i,j,offsets[i]+shifts[j]) for i,j in product(range(3),repeat=2)]
        self.assertEqual(set(spectrum(3,E)), {10})
        self.assertEqual(SpanMatcher(3,E).width, 0)

    def test_intermediate_cut(self):
        n, E = chain(2, 3)
        model = SpanMatcher(n, E)
        check_witness(n, E, 2, model.find(2))
        self.assertGreater(model.stats["anchor_splits"], 0)

    def test_many_options(self):
        n, E = chain(13, 3, True)
        s = SpanMatcher(n, E)
        check_witness(n, E, 2, s.find(2))
        self.assertGreater(s.stats["robust_lists"], 0)
        self.assertGreater(s.stats["pruned"], 0)

    def test_low_rank_branch(self):
        n, E = two_sources()
        s = SpanMatcher(n, E)
        p = ((1,-1,0), (1,0,0), (0,-1,1))
        result = s._search(p)
        check_witness(n, E, 1, result)
        self.assertIn(0, result)
        self.assertGreater(s.stats["flat_splits"], 0)

    def test_matching_recombination(self):
        self.assertEqual(recombination(6), 16)

    def test_linkage(self):
        paths, cut = linkage(range(5), [(0,1),(1,2),(2,0),(3,4)], (0,2,3), (1,2,4))
        self.assertEqual(len(paths), 3)
        self.assertEqual(len(cut), 3)
        self.assertIn((2,), paths)

    def test_integer_samples(self):
        E = [(i,j,i*j-2*j) for i,j in product(range(4),repeat=2)]
        E.append((0,0,9))
        ref = assignment(4,E)
        gains, B = samples(4,E,ref.ids)
        for p in permutations(range(4)):
            idx = tuple(i*4+j for i,j in enumerate(p))
            self.assertEqual(sum(E[i][2] for i in idx)-ref.value,
                             sum(sum(x*y for x,y in zip(gains,B[i])) for i in idx))

    def test_enormous_gaps(self):
        E = [(i,i,0) for i in range(4)]+[(0,1,10**50),(1,0,2),(2,3,2),(3,2,-100)]
        model = compressed(4,E)
        self.assertLess(model.width, 20)
        result = spectrum(4,E)
        self.assertEqual(set(result), {0, 10**50+2, -98, 10**50-96})
        for val, ids in result.items():
            check_witness(4,E,val,ids)
