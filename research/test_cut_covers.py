"""Regression tests of cut profiles, the two matchers and the colorful Hall step."""
from itertools import combinations, combinations_with_replacement
from math import comb
from unittest import TestCase

from cut_profiles import CutCover, assignment_network, bit_masks, independent, single_cuts, union_rank
from fractional_span import CoverMatcher
from gammoid import Gammoid
from odd_blocks import OddBlocks, _different_blocks
from verify_cut_covers import (_multisets, by_choices, cycle_blocks, general_graph,
                               hall_lower, verify_spectrum)


class Menus(TestCase):
    def test_one_cut_not_enough(self):
        arcs = [(x,v) for x in (0,1) for v in (3,4,5)]
        net = Gammoid(6, arcs, [0,1,2])
        family = [single_cuts(net, v, 3) for v in (3,4,5)]
        self.assertEqual([net.boundary((v,)) for v in (3,4,5)], [(3,), (4,), (5,)])
        self.assertIn(frozenset({0,1}), family[0])
        self.assertEqual(union_rank(family), 2)
        self.assertFalse(independent(family))
        for pair in combinations(family, 2):
            self.assertTrue(independent(pair))

    def test_unreachable_and_duplicates(self):
        graph = Gammoid(5, [(0,2),(2,3),(3,2)], (0,1))
        cover = CutCover(graph, range(5), 2)
        self.assertEqual(cover.menus[4], (frozenset(),))
        self.assertEqual(list(cover.boxes(0)), [()])
        self.assertEqual(list(cover.boxes(1)), [((0,1,2,3),)])
        self.assertEqual(cover.menus[2], cover.menus[0])
        self.assertFalse(independent([cover.menus[2]]*2))
        with self.assertRaises(ValueError):
            list(cover.boxes(3))

    def test_simultaneous_subtuples(self):
        net = Gammoid(9, [], range(9))
        c = CutCover(net, range(9), 2)
        target = (0, 3, 6)
        def separates(partition):
            return sum(any(x in target for x in row) for row in partition.classes) == 3
        self.assertFalse(any(separates(p) for p in c.partitions(2)))
        self.assertTrue(any(separates(p) for p in c.partitions(3)))

    def test_projected_bits(self):
        for n in range(1, 14):
            for s in range(1, min(n, 4)+1):
                for subset in combinations(range(n),s):
                    self.assertTrue(any(len({x&m for x in subset}) == s
                                        for m in bit_masks(n,s)))

    def test_optional_columns(self):
        mandatory = [(0,1), (1,2)]
        net = assignment_network(4, mandatory, [(0,1), (3,), (1,2)])
        self.assertTrue(net.extends((4,5)))
        self.assertFalse(net.extends((4,6)))
        self.assertIsNone(assignment_network(2, [(0,), (0,)]))
        with self.assertRaises(ValueError):
            assignment_network(2, [(0,), (2,)])


class General(TestCase):
    def test_base_cases(self):
        self.assertEqual(CoverMatcher(0, []).spectrum(), {0:()})
        self.assertEqual(CoverMatcher(1, []).spectrum(), {})
        self.assertEqual(CoverMatcher(4, [(0,2,0)]).spectrum(), {})
        self.assertEqual(CoverMatcher(2, [(1,0,-1),(0,1,22)]).spectrum(), {-1:(0,),22:(1,)})
        for case in [[(1,1,0)], [(0,2,0)], [(0,1,1.5)]]:
            with self.assertRaises(ValueError):
                CoverMatcher(2, case)

    def test_nonbipartite(self):
        # K4 is nonbipartite and its double cover splits into two matchings.
        rows = [(0,1,-2),(2,3,8),(0,2,22),(1,3,9),(2,1,1),(0,3,9901)]
        model = CoverMatcher(4, rows)
        verify_spectrum(4, rows, model.spectrum(), {6,31,9902})
        self.assertEqual(model.width, 2*(9902-6))
        self.assertTrue(model.stats["negative_lower"])
        self.assertTrue(model.stats["positive_lower"])

    def test_zero_central_graph(self):
        model = CoverMatcher(4, [(u,v,10**25+u+v) for u,v in combinations(range(4),2)])
        self.assertEqual(model.width, 0)
        self.assertEqual(set(model.spectrum()), {2*10**25+6})

    def test_signed_compression(self):
        n = 6
        rows = [(u, v, (10**52 if (u*v)%2 else 0)-(u+v)*10**31)
                for u,v in combinations(range(n),2)]
        result = general_graph(n, rows, compress=True)
        self.assertEqual(result["shrunk"], 1)

    def test_odd_cycles_add_fractional_totals(self):
        rows = [(s+i,s+(i+1)%3,0) for s in (0,3) for i in range(3)]
        rows.append((0,3,1))
        model = CoverMatcher(6, rows)
        self.assertEqual(set(model.spectrum()), {1})
        self.assertEqual(model.width, 2)
        self.assertEqual(CoverMatcher(6,rows[:-1]).spectrum(), {})


class Blocks(TestCase):
    def test_replacement_can_be_necessary(self):
        edges = [(i,(i+1)%5,0) for i in range(5)]
        edges += [(x,j,1) for x in (5,6) for j in (0,1,2)] + [(7,3,1)]
        instance = OddBlocks(8, edges, [range(5)])
        picked = instance._lift(((0,(0,1,2)),))
        self.assertIn(11, picked)
        self.assertEqual(instance.stats["changed_port"],1)
        verify_spectrum(8, edges, instance.spectrum(), {3})

    def test_two_coupled_activations(self):
        rows = [[0,1,2,5,6,7] for _ in range(4)] + [[3,8], [3]]
        n, e, blocks = cycle_blocks([5,5], 4, [1,0], rows)
        model = OddBlocks(n, e, blocks)
        fixed = ((0,(0,1,2)), (1,(5,6,7)))
        picked = model._lift(fixed)
        self.assertEqual(model.stats["changed_port"],2)
        verify_spectrum(n, e, {3:picked}, {3})
        self.assertIn(3, model.spectrum())

    def test_arbitrary_block_prices(self):
        n,e,b = cycle_blocks([3]*3, 2, [10**50,-12,9], [range(9)]*5)
        model = OddBlocks(n,e,b)
        verify_spectrum(n,e,model.spectrum(),
                        {10**50-3+2*t for t in (10**50,-12,9)})

    def test_distinct_block_filter(self):
        g, h = (0,1,2), (3,4,5,6,7)
        options = {g:{0:(0,1,2),1:(10,11,12)},h:{0:(0,1,2,3,4)}}
        choices = list(_different_blocks((g,h), options, (2,7)))
        self.assertTrue(choices)
        self.assertTrue(all(v==22 and pair[0][0]==1 and pair[1][0]==0 for v,pair in choices))

    def test_invalid_representation(self):
        for args in [(2,[],[[0,1]]),(3,[(0,1,0)],[[0,1,2]]),
                     (4,[(2,3,0)],[[0],[1]]),(4,[(0,1,0)],[[0],[1]]),
                     (4,[(0,1,1),(0,1,0)],[[0],[1]])]:
            with self.assertRaises(ValueError):
                OddBlocks(*args)
        with self.assertRaises(ValueError):
            OddBlocks(4,[(0,1,0),(1,2,0),(0,2,0),(3,0,0),(3,1,1)],[[0,1,2]])

    def test_empty_and_saturated(self):
        self.assertEqual(OddBlocks(0, [], []).spectrum(), {0:()})
        self.assertEqual(OddBlocks(2, [(0,1,-7)], [[1]]).spectrum(), {-7:(0,)})
        self.assertEqual(OddBlocks(2, [], [[1]]).spectrum(), {})
        self.assertEqual(OddBlocks(2, [], [[0],[1]]).spectrum(), {})

    def test_need_all_omissions(self):
        # If only the second slot is omitted, the wildcard can use the
        # second color. No actual matching can fill both first slots.
        a = (3, 0, 4)
        b = (3, 4, 4)
        wild = (3, 2, 6)  # Give the second slot all neighbors of the group.
        self.assertTrue(by_choices(wild, wild, (7,)))
        self.assertFalse(hall_lower(a,b,(7,)))
        self.assertFalse(by_choices(a,b,(7,)))

    def test_multiset_ranges(self):
        all_rows = list(combinations_with_replacement(range(5),4))
        self.assertEqual(len(all_rows), comb(8,4))
        sliced = [x for start in range(0,len(all_rows),7)
                  for x in _multisets(5,4,start,min(start+7,len(all_rows)))]
        self.assertEqual(sliced, all_rows)
