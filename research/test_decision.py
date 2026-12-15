"""Checks for the separate decision and certificate-only modes."""

import unittest
from collections import Counter

import decision as d
from verify_decision import table, valid
from decision_cases import (
    petstar,
    crossing,
    translated,
    optional,
    regular,
    expanded_rows,
    grid,
    generate,
    BOARD,
    board_graph,
    lift,
    rare,
    triple_blocks,
)


class DecisionTests(unittest.TestCase):
    def trial(self, n, E, t, want, exact=True):
        q = dict(n=n, r=t, edges=E)
        z = d.solve(q, exact=exact)
        self.assertEqual(z["verdict"], want)
        if want == "yes":
            self.assertTrue(valid(q, z["witness"]))
        else:
            self.assertIsNone(z["witness"])
        if not exact:
            self.assertNotIn("splits", z["stats"])
        return z

    def test_empty_and_short(self):
        self.trial(0, [], 0, "yes")
        self.trial(2, [], 0, "no")
        self.trial(3, [(0, 1, 0), (1, 2, 0)], 0, "no")
        self.trial(0, [], -1, "no")
        self.trial(0, [], 1, "no")

    def test_bad_input(self):
        for edge in [(0, 0, 0), (1, 2, 0), (0, 1, 2), (0, 1), (1, 0, False)]:
            with self.assertRaises(ValueError):
                d.solve(dict(n=2, r=0, edges=[edge]))

    def test_forced_chain(self):
        E = [(1, 0, 1), (1, 2, 0), (3, 2, 0), (3, 4, 1), (5, 4, 0)]
        self.trial(6, E, 1, "yes")
        self.trial(6, E, 2, "no")

    def test_parallel_forced_pair(self):
        E = [(0, 1, 0), (0, 1, 1), (0, 1, 1), (1, 2, 1), (2, 3, 1)]
        for c in range(3):
            self.trial(4, E, c, "yes" if c else "no")

    def test_parallel_contraction(self):
        E = [(0, 1, 0), (0, 1, 1), (0, 2, 1), (1, 2, 1), (1, 3, 0), (2, 3, 1), (2, 3, 0)]
        for c in range(3):
            self.trial(4, E, c, "yes")

    def test_cycle_gap(self):
        E = [(j, (j + 1) % 6, j % 2) for j in range(6)]
        for t in range(4):
            self.trial(6, E, t, "yes" if t in (0, 3) else "no", False)

    def test_general_graph(self):
        E = [(i * 3 + j, i * 3 + (j + 1) % 3, 0) for i in range(2) for j in range(3)]
        E.extend((j, j + 3, 1) for j in range(3))
        for k in range(4):
            self.trial(6, E, k, "yes" if k % 2 else "no")

    def test_singular_pivot(self):
        self.assertEqual(d.pfaffian([[0, 0], [0, 0]], 101), 0)
        self.assertEqual(d.pfaffian([], 101), 1)
        A = [[0, 0, 5, 7], [0, 0, 11, 13], [-5, -11, 0, 0], [-7, -13, 0, 0]]
        self.assertEqual(d.pfaffian(A, 101), 12)

    def test_interpolation(self):
        for D in (0, 1, 5, 20):
            for k in range(D + 1):
                row = d.interpolation(D, k, 97)
                for j in range(D + 1):
                    self.assertEqual(
                        sum(c * pow(x, j, 97) for x, c in enumerate(row)) % 97, int(j == k)
                    )

    def test_even_cancellation(self):
        V = frozenset(range(4))
        E = tuple(d._edge(i, j, 0, (j,)) for i in range(2) for j in (2, 3))
        self.assertEqual(d.signed(V, E, dict.fromkeys(E, 1), 0, 101, Counter()), 0)
        self.trial(4, [(a.u, a.v, 0) for a in E], 0, "yes", False)

    def test_forest_reduction(self):
        V = frozenset(range(4))
        E = tuple(d._edge(i, (i + 1) % 4, i % 2, (i,)) for i in range(4))
        p, r = d.potentials(V, E)
        self.assertEqual(d.gcd(*r), 4)
        self.assertTrue((2 - sum(p.values())) % 4)

    def test_nonintegral_shadow(self):
        V = frozenset(range(4))
        E = tuple(d._edge(i, (i + 1) % 4, (i % 2), (i,)) for i in range(4))
        b = (0, 1, 0, 0)
        self.assertEqual(d.strip(V, E, b, 1, 1), (1, None))
        self.assertEqual(d.strip(V, E, b, 1, -1), (0, None))

    def test_signed_lift(self):
        E = [(0, 2, -2), (0, 3, 1), (1, 2, 3), (1, 3, 0)]
        n, arcs, h = lift(4, E)
        for c in range(7):
            self.trial(n, arcs, c, "yes" if c - h in (-2, 4) else "no", False)

    def test_unique_interior(self):
        weights = table(14, board_graph(BOARD))
        self.assertEqual(sum(x[0] for x in weights.values()), 424)
        self.assertEqual(weights[0][0], 1)
        q = rare()
        self.assertEqual((q["n"], q["r"], len(q["edges"])), (222, 58, 243))
        z = self.trial(q["n"], q["edges"], q["r"], "yes", False)
        self.assertEqual(z["stats"]["nodes"], 1)
        self.assertEqual(
            z["stats"].get("path_vertices", 0) + 2 * z["stats"].get("merged", 0), 208
        )

    def test_crossings(self):
        W = triple_blocks(2)
        n, E, h = lift(12, board_graph(W))
        vals = table(12, board_graph(W))
        self.assertNotIn(19, vals)
        self.trial(n, E, 19 + h, "no")

    def test_marker_convolution(self):
        for m in (2, 3):
            q = petstar(m)
            self.trial(q["n"], q["edges"], q["r"], "no", False)
            for k in range(0, 2 * m + 1, 2):
                self.trial(q["n"], q["edges"], k, "yes", False)

    def test_forced_layer(self):
        n, E, t = grid()
        self.assertNotIn(t, table(n, E))
        q = generate("stacked")
        self.assertEqual((q["n"], q["r"]), (7686, 217))
        z = self.trial(q["n"], q["edges"], q["r"], "no", False)
        self.assertGreater(z["stats"].get("residue_cutoff", 0), 0)

    def test_cyclic_displacement(self):
        q = generate("ring")
        z = self.trial(q["n"], q["edges"], q["r"], "no", False)
        self.assertGreater(z["stats"].get("walk_cutoff", 0), 0)

    def test_crossing_prices(self):
        E = [(0, 3, 8), (0, 4, 7), (1, 4, 2), (1, 5, 5), (2, 5, -1), (2, 3, 3)]
        n, F, h = lift(6, E)
        for k in [9, 11, 15]:
            self.trial(n, F, k + h, "no" if k == 11 else "yes", False)

    def test_modulus_missing_from_the_differences(self):
        n, E, t, hidden = crossing(7)
        A = table(n, E)
        self.assertEqual(sum(x for x, _ in A.values()), 229376)
        self.assertEqual((A[226][0], A[228][0]), (1155, 1810))
        self.assertNotIn(t, A)
        values = {v for a, b, v in E}
        self.assertNotIn(hidden, {a - b for a in values for b in values})
        excluded = [m for m in range(2, max(values) + 1) if all((w - t) % m for w in A)]
        self.assertEqual(excluded, [47])
        q = generate("crossing")
        self.assertEqual((q["n"], len(q["edges"]), q["r"]), (4004, 4058, 227))
        result = self.trial(q["n"], q["edges"], q["r"], "no", False)
        self.assertGreater(result["stats"].get("residue_cutoff", 0), 0)

    def test_translated_layers(self):
        n, E, t, mod = translated(0)
        A = table(n, E)
        self.assertNotIn(t, A)
        self.assertEqual((sum(x for x, _ in A.values()), t), (229376, 255))
        F = tuple(d._edge(u, v, c, (i,)) for i, (u, v, c) in enumerate(E))
        _, levels, _ = d._mod_image(frozenset(range(n)), F, t, mod)
        self.assertEqual(list(levels), [67, 114])
        full = generate("translated")
        self.assertEqual((full["n"], len(full["edges"])), (4446, 4500))

    def test_repeated_options(self):
        n, E, t = optional(0)
        A = table(n, E)
        self.assertEqual((n, len(E), t), (18, 144, 227))
        self.assertEqual((len(A), sum(x for x, _ in A.values())), (1312, 117440512))
        self.assertNotIn(t, A)
        self.assertTrue(all(any((k - t) % m == 0 for k in A) for m in range(2, 159)))
        F = tuple(d._edge(a, b, c, (j,)) for j, (a, b, c) in enumerate(E))
        stats = Counter()
        state, answer = d.cheaper_options(frozenset(range(n)), F, t, 2147483647, stats)
        self.assertEqual((state, answer), ("reject", None))
        self.assertEqual(stats["price_checks"], 2)

    def test_price_witness(self):
        E = [(0, 1, 1), (0, 1, 12), (2, 3, 4), (2, 3, 15), (4, 5, 2)]
        F = tuple(d._edge(u, v, w, (j,)) for j, (u, v, w) in enumerate(E))
        state, item = d.cheaper_options(frozenset(range(6)), F, 18, 101, Counter())
        self.assertEqual(state, "accept")
        self.assertTrue(valid(dict(n=6, edges=E, r=18), item))

    def test_regular_gap(self):
        n, E, t = regular()
        A = table(n, E)
        self.assertEqual(
            (len(A), min(A), max(A), sum(k for k, _ in A.values())), (1154, 1178, 2826, 7512)
        )
        self.assertEqual((A[t - 1][0], A[t + 1][0]), (8, 10))
        self.assertNotIn(t, A)
        self.assertTrue(all(any((w - t) % m == 0 for w in A) for m in range(2, 293)))
        V = frozenset(range(n))
        F = tuple(d._edge(a, b, w, (j,)) for j, (a, b, w) in enumerate(E))
        before = []
        for price, plan in d.charge_plans(V, F, t):
            opts = [set() for _ in V]
            for e, (a, b) in zip(F, plan):
                opts[e.u].add(a)
                opts[e.v].add(b)
            before.append(d._frontiers(opts, price, 10**7)[0].get(price, 0))
        self.assertEqual(min(before), 1705)
        q = generate("regular")
        self.assertEqual((q["n"], len(q["edges"]), q["r"]), (15920, 15948, 1799))
        result = self.trial(q["n"], q["edges"], q["r"], "no", False)
        self.assertGreater(result["stats"]["profile_checks"], 0)
        self.assertLessEqual(result["stats"]["profile_checks"], (n + 1) ** 2)

    def test_joint_choice(self):
        # Two distinct pairs of charges have equal sums. Keep both. Either
        # end can have alternatives pointing at other vertices instead.
        E = [(0, 1, 2), (0, 1, 2), (0, 2, 1), (1, 3, 2), (2, 3, 0)]
        F = tuple(d._edge(u, v, c, (i,)) for i, (u, v, c) in enumerate(E))
        pairs = ((1, 1), (0, 2), (1, 0), (2, 0), (0, 0))
        groups = d.charge_groups(range(4), F, pairs)
        front = d._frontiers([[s for s, _ in row] for row in groups], 2, 10)
        labels = list(d._profiles(groups, 2, front))
        self.assertEqual(front[0][2], 2)
        self.assertEqual({(p[0], p[1]) for p in labels}, {(1, 1), (0, 2)})

    def test_expanded_rows(self):
        for size in (3, 4):
            n, E, t, compact = expanded_rows(size)
            self.assertEqual(len({(a, b) for a, b, c in E}), len(E))
            V = frozenset(range(n))
            F = tuple(d._edge(a, b, w, (j,)) for j, (a, b, w) in enumerate(E))
            for _ in range(9):
                M = d.optimize(V, F, [0] * len(F))
                X = d._assignment_shore(V, F, M)
                self.assertEqual(len(X), 2 * size - 1)
                cross = [int((e.u in X) != (e.v in X)) for e in F]
                H = d.optimize(V, F, [-c for c in cross])
                self.assertEqual(sum(cross[j] for j in H), 1)
                V, F = d._shrink(V, F, X)
            self.assertEqual((len(V), len(F)), (18, len(compact)))
            renumber = {v: i for i, v in enumerate(sorted(V))}
            A = table(18, [(renumber[e.u], renumber[e.v], e.value) for e in F])
            B = table(18, compact)
            self.assertEqual(
                {c: num for c, (num, _) in A.items()}, {c: num for c, (num, _) in B.items()}
            )
            self.assertNotIn(t, A)

    def test_periods(self):
        from joint_counts import rings, three, certificate

        box = three(1)
        self.assertEqual(box.periods, (10, 12, 55))
        self.assertEqual(box.sizes, (9, 8, 6))
        for labels in (
            [[(i - 2,) for _ in range(n)] for i, n in enumerate(box.free)],
            [[(i * 13 + j,) for j in range(n)] for i, n in enumerate(box.free)],
        ):
            certificate(box, labels)
        q = rings(box.periods, box.sizes, shuffle=7)
        self.assertEqual((q["n"], len(q["edges"]), q["r"]), (1032, 8160, 258))
        z = self.trial(q["n"], q["edges"], 258, "no", False)
        self.assertEqual(z["stats"]["price_bound_cutoff"], 1)
        for target in (257, 259):
            w = self.trial(q["n"], q["edges"], target, "yes", False)
            self.assertEqual(w["stats"]["packed_cycles"], 23)
            self.assertEqual(w["stats"]["packed_witness"], 1)

    def test_joint_lattice(self):
        from joint_counts import hadamard, certificate

        box = hadamard(2, 1)
        for mode in range(3):
            tags = []
            for i, n in enumerate(box.free):
                tags.append(
                    [(i * (i - 1) + j * (mode > 0), -i + j * j * (mode == 2)) for j in range(n)]
                )
            certificate(box, tags)

    def test_signed_projection(self):
        q = generate("gated")
        self.assertEqual((q["n"], len(q["edges"]), q["r"]), (174, 490, 43))
        V = frozenset(range(q["n"]))
        E = tuple(d._edge(x, y, w, (k,)) for k, (x, y, w) in enumerate(q["edges"]))
        stats = Counter()
        self.assertEqual(
            d.centered_layers(V, E, 43, d.potentials(V, E), stats), ("reject", None)
        )
        self.assertEqual((stats["centered_layers"], stats["change_tables"]), (2, 2))
        for target in (42, 44):
            self.trial(q["n"], q["edges"], target, "yes", False)

    def test_shared_columns(self):
        import agreement
        from decision_cases import budget

        n, E, t = budget()
        self.assertEqual((n, len(E), t), (62, 409, 230))
        roles = tuple((u, v) for u, v, w in E)
        sides = d._bipartition(frozenset(range(n)), roles)
        P, lift0 = agreement.assignment(*sides, roles, [w for u, v, w in E], t)
        a = agreement.separate(P, 6)
        P.check(a)
        self.assertEqual((a.status, a.value), ("cut", 1))
        self.assertEqual([k for j, k in enumerate(P.demand) if a.prices[j]], [7])
        q = generate("budget")
        self.assertEqual((q["n"], len(q["edges"]), q["r"]), (604, 951, 230))
        for s in (229, 230, 231):
            expected = "no" if s == t else "yes"
            result = self.trial(q["n"], q["edges"], s, expected, False)
            self.assertEqual(result["stats"]["balance_cut" if s == t else "balance_hit"], 1)

    def test_balanced_mixture(self):
        import agreement

        E = [(0, 2), (0, 3), (1, 2), (1, 3)]
        P, _ = agreement.assignment((0, 1), (2, 3), E, (1, 0, 0, 1), 1)
        z = agreement.separate(P, 5)
        self.assertEqual(z.status, "mixture")
        self.assertEqual(len(z.mixture), 2)
        P.check(z)
        self.trial(4, [(u, v, int(v == u + 2)) for u, v in E], 1, "no", False)

    def test_opposite_errors(self):
        import local_prices

        self.assertGreater(local_prices.check_trial(2), 0)
        G = local_prices.Routes(2, 1)
        q = G.input()
        self.assertEqual(set(table(q["n"], q["edges"])), {0, 2})

    def test_balancing_oracle(self):
        from agreement import Paths

        P = Paths([[(0, 0, 1), (1, 1, 1)], [(0, 0, 1), (2, 1, 1)]], 0, [1, 1])
        z = P.probe(10)
        self.assertEqual(z.status, "cut")
        P.check(z)
        P = Paths([[(0, 0, 1)], [(0, 0, -1)]], 0, [0])
        z = P.probe(2)
        self.assertEqual(z.status, "hit")
        P.check(z)

    def test_stopping_rule(self):
        # Exercise the fallback even if the polynomial tests would settle
        # this small graph. Disable only the first pass via the test double.
        from unittest.mock import patch

        original = d._gaps

        def stop(V, E, t, p, stats, *args):
            if stats["nodes"] == 1:
                return "unknown", (V, E, t, ())
            return original(V, E, t, p, stats, *args)

        with patch.object(d, "_gaps", side_effect=stop):
            E = [(0, 1, 1), (2, 3, 1), (1, 2, 0), (3, 0, 0)]
            self.trial(4, E, 1, "unknown", False)
            self.trial(4, E, 2, "unknown", False)
            self.assertEqual(self.trial(4, E, 2, "yes")["stats"]["splits"], 1)
            self.assertEqual(self.trial(4, E, 1, "no")["stats"]["splits"], 1)


if __name__ == "__main__":
    unittest.main()
