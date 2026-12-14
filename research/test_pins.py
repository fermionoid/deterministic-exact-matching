"""Finite checks for the two-pin search. Run with Python 3.10+."""
from functools import cache
from itertools import combinations, product
from random import Random
import unittest

from pins_cnf import Formula, members, verify_witness
from verify_pins import inspect_five, inspect_sharpness


class PinsTest(unittest.TestCase):
    def test_one_pin_is_not_enough(self):
        self.assertEqual(inspect_sharpness(), {0: 3, 1: 3})
        k33 = [(a, b+3, int((b-a) % 3 == 1))
               for a, b in product(range(3), repeat=2)]
        with self.assertRaisesRegex(ValueError, "certificate"):
            verify_witness(6, k33)
        with self.assertRaisesRegex(ValueError, "expected exactly"):
            verify_witness(4, [(0, 1, 0), (2, 3, 1)])

    def test_reduced_diagrams(self):
        self.assertEqual(inspect_five(), {"lists": 24576, "diagrams": 768})

    def test_connectives(self):
        f = Formula(10, 3)
        a, b = f.var(), f.var()
        c = f.conjunction(a, -b)
        d = f.either(a, -b)
        for vals in product((False, True), repeat=4):
            bits = [False, True, *vals]
            literal = lambda x: bits[abs(x)] == (x > 0)
            good = all(any(map(literal, clause)) for clause in f.clauses)
            self.assertEqual(good, (bits[c] == (bits[a] and not bits[b])
                                    and literal(d) == (bits[a] or not bits[b])))

    def test_cycle_and_chords(self):
        for n, s in [(10, 3), (12, 4), (12, 3)]:
            f = Formula(n, s)
            for i in range(n//2):
                self.assertEqual(f.edge(2*i, 2*i+1), (1, -1, -1))
            self.assertEqual(f.edge(2*s-1, 0), (-1, 1, -1))
            for i, j in combinations(range(2*s), 2):
                if j-i in (1, 2*s-1):
                    continue
                if (j-i) % 2:
                    self.assertEqual(f.edge(i, j), (-1,)*3)
                else:
                    self.assertTrue(all(v > 1 for v in f.edge(i, j)))
        with self.assertRaises(ValueError):
            Formula(10, 4)

    def test_residue_circuit(self):
        # Evaluate the exact same gates used by the DIMACS generator, with
        # several assignments to its free edge variables. Compare every even
        # subset to a separate explicit list of all its partial matchings.
        random = Random(3179)
        for n, s in [(10, 3), (12, 4), (12, 3)]:
            f = Formula(n, s)
            free = {e: f.edge(*e) for e in combinations(range(n), 2)}
            prefix = len(f.clauses)
            tables = {S: f.residues(S) for S in range(1 << n)
                      if not S.bit_count() % 2}
            for _ in range(3):
                values = {1: True}
                edges = {}
                for e, code in free.items():
                    if code[0] > 1:
                        if random.random() < 0.46:
                            edges[e] = random.randrange(3)
                        for i, x in enumerate(code):
                            values[x] = (edges.get(e) == i)
                    elif 1 in code:
                        edges[e] = code.index(1)
                def literal(x):
                    return values[abs(x)] == (x > 0)
                # A gate definition ends in (gate OR negated inputs).
                # Its identifier is larger than all its input identifiers.
                for clause in f.clauses[prefix:]:
                    if clause[0] > 0:
                        values[clause[0]] = not any(map(literal, clause[1:]))
                self.assertTrue(all(any(map(literal, c)) for c in f.clauses))

                @cache
                def enumerate_matchings(verts):
                    if not verts:
                        return [()]
                    v = verts[-1]
                    return [m+((u, v),) for u in verts[:-1] if (u, v) in edges
                            for m in enumerate_matchings(tuple(t for t in verts[:-1] if t != u))]

                for mask, code in tables.items():
                    found = {i for i, x in enumerate(code) if literal(x)}
                    want = {sum(edges[e] for e in m) % 3
                            for m in enumerate_matchings(tuple(members(mask)))}
                    self.assertEqual(found, want)


if __name__ == "__main__":
    unittest.main()
