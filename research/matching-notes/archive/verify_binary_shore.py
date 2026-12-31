"""Section 107.4, the positive B and constant V-A case.

compress() uses two spectrum calls and ordinary matching optimizations.  Its
callbacks below enumerate tiny matchings for independent verification only.
Edge numbers are local to the current tuple.  A query is (offset, coefficients).
Each answer is marginal, with one witness per (cost, bit) for that query.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random

if __package__:
    from .unweighted import maximum
else:
    from unweighted import maximum


def _value(query, matching):
    offset, coefficients = query
    return offset + sum(coefficients[i] for i in matching)


def compress(V, edges, A, B, queries, solve, maximize, stats):
    """Use the verified three-shore hypotheses of 107.4.

    solve(U, E, queries) returns (cost -> witness, list of marginal maps).
    maximize(U, coefficients) works on the input graph induced by U, using
    original edge numbers.  The specified vertex sets must admit a PM.
    """
    zero = (0,) * len(edges)
    outside_A = V - A
    F = maximize(outside_A, zero)
    ports = [u if u not in B else v for i in F for u, v, _ in [edges[i]]
             if (u in B) != (v in B)]
    if len(ports) != 2:
        raise ValueError("expected two contacts between C and B")
    p, q = ports
    touches = {i for i, (u, v, _) in enumerate(edges) if u in B or v in B}
    open_part = tuple(i for i in F if i in touches)

    # Solve B once.  Its query offsets use one fixed completion on V-B.
    fixed = maximize(V - B, zero)
    internal = tuple(i for i, (u, v, _) in enumerate(edges) if u in B and v in B)
    subqueries = [(_value(query, fixed), tuple(query[1][i] for i in internal))
                  for query in queries]
    closed, bits = solve(B, tuple(edges[i] for i in internal), subqueries)
    stats["B calls"] += 1
    default = {cost: tuple(internal[i] for i in pm) for cost, pm in closed.items()}

    # options[j] is the default expansion of reduced edge j.  Exactly one
    # selected edge at p carries B, including the special virtual edge.
    reduced, options = [], []
    modes = {}

    def add(u, v, expansion):
        cost = sum(edges[i][2] for i in expansion)
        reduced.append((u, v, cost))
        options.append(expansion)

    add(p, q, open_part)
    modes[0] = None
    for i, (u, v, _) in enumerate(edges):
        if i in touches:
            continue
        if p not in (u, v):
            add(u, v, (i,))
            continue
        for cost, extra in default.items():
            modes[len(reduced)] = cost
            add(u, v, (i,) + extra)
    composed = [(off, tuple(sum(coeff[i] for i in opt) for opt in options))
                for off, coeff in queries]
    for edge_id in modes:
        composed.append((0, tuple(int(i == edge_id) for i in range(len(reduced)))))
    spec, responses = solve(V - B, tuple(reduced), composed)
    stats["reduced calls"] += 1

    def lift(pm):
        return tuple(edge for j in pm for edge in options[j])

    witnesses = {cost: lift(pm) for cost, pm in spec.items()}
    answers = [{key: lift(pm) for key, pm in row.items()}
               for row in responses[:len(queries)]]
    # A witness for just the selected option suffices.  No joint answer
    # about the option and any original query is used.
    opened = []
    for _, coefficients in queries:
        opened.append((maximize(outside_A, coefficients),
                       maximize(outside_A, tuple(-c for c in coefficients))))
    for j, (edge_id, cost_b) in enumerate(modes.items(), len(queries)):
        for (total, used), pm in responses[j].items():
            if not used:
                continue
            current = lift(pm)
            if cost_b is None:
                kept = tuple(i for i in current if edges[i][0] in A)
            else:
                kept = tuple(i for i in current if i not in touches)
            for index, query in enumerate(queries):
                if cost_b is None:
                    variants = opened[index]
                else:
                    variants = (tuple(internal[i] for i in bits[index][cost_b, value])
                                for value in (0, 1) if (cost_b, value) in bits[index])
                for other in variants:
                    actual = kept + other
                    key = total, _value(query, actual)
                    if key not in answers[index]:
                        stats["new open bits" if cost_b is None else "new closed bits"] += 1
                        answers[index][key] = actual
    return witnesses, answers


def _matchings(V, edges):
    """Exhaustive small-instance oracle with labeled parallel edges."""
    adjacent = {u: [] for u in V}
    for i, (u, v, _) in enumerate(edges):
        if u in V and v in V and u != v:
            adjacent[min(u, v)].append((max(u, v), i))

    @lru_cache(None)
    def rec(S):
        if not S:
            return ((),)
        u = min(S)
        return tuple((i,) + tail for v, i in adjacent[u] if v in S
                     for tail in rec(S - {u, v}))
    return rec(V)


def _oracle(V, edges, queries):
    spectrum, answers = {}, [{} for _ in queries]
    for pm in _matchings(V, edges):
        cost = sum(edges[i][2] for i in pm)
        spectrum.setdefault(cost, pm)
        for index, query in enumerate(queries):
            bit = _value(query, pm)
            assert bit in (0, 1)
            answers[index].setdefault((cost, bit), pm)
    return spectrum, answers


def _queries(V, edges, rng):
    # Test all incidence indicators, then nontrivial affine forms.  The
    # degree equations allow large signed coefficients without changing a bit.
    out = [(0, tuple(int(i == j) for i in range(len(edges)))) for j in range(len(edges))]
    for _ in range(6):
        point = rng.randrange(len(V))
        price = [rng.randrange(-(1 << 70), 1 << 70) for _ in V]
        sign = rng.choice((-1, 1))
        coeff = tuple(price[u] + price[v] + (sign * rng.randrange(2)
                      if point in (u, v) else 0) for u, v, _ in edges)
        out.append((int(sign == -1) - sum(price), coeff))
    return tuple(out)


def _instance(na, nb, cells, rng, huge):
    # One vertex of each odd clique sees all P.  The others all see the same
    # P vertex, so an odd clique can never take three contacts.  C has no PM.
    # B can use only its first two vertices externally.
    A = frozenset(range(na))
    B = frozenset(range(na, na + nb))
    ports = {na, na + 1}
    P = frozenset(range(na + nb, na + nb + len(cells) + 2))
    start = na + nb + len(P)
    groups = []
    for size in cells:
        groups.append(frozenset(range(start, start + size)))
        start += size
    V = frozenset(range(start))
    bound = 1 << 100 if huge else 4
    price = [rng.randrange(-bound, bound) for _ in V]
    edges = []

    def add(u, v, charge):
        if rng.randrange(2):
            u, v = v, u
        edges.append((u, v, charge + price[u] + price[v]))

    for U in (A, B, *groups):
        for u, v in combinations(sorted(U), 2):
            charge = rng.randrange(-3, 4) if U == A or (U == B and ports & {u, v}) else 0
            add(u, v, charge)
            if rng.randrange(9) == 0:
                add(u, v, charge)
    for u in P:
        for v in A | ports:
            add(u, v, rng.randrange(-2, 3) if v in A else 0)
        for U in groups:
            for v in U:
                if v == min(U) or u == min(P):
                    add(u, v, 0)
    # Enforce positive width, with both equal and unequal parallel choices.
    for u in (0, na):
        for increment in (4, 4, -4):
            add(u, u + 1, increment)
    rng.shuffle(edges)
    return V, tuple(edges), A, B


def check(V, edges, A, B, rng, stats):
    queries = _queries(V, edges, rng)
    C = V - A - B
    completions = {U: _matchings(U, edges) for U in (V - A, V - B)}

    def maximize(U, coeff):
        return max(completions[U], key=lambda pm: sum(coeff[i] for i in pm))

    assert not _matchings(C, edges)
    assert len({sum(edges[i][2] for i in pm) for pm in completions[V - A]}) == 1
    for x, y in combinations(V, 2):
        remaining = [(u, v) for u, v, _ in edges if not {u, v} & {x, y}]
        assert len(maximum(len(V), remaining)) * 2 == len(V) - 2
        stats["bicritical deletion checks"] += 1
    for U in (A, B):
        assert len(_oracle(U, edges, ())[0]) > 1
    direct, bits = _oracle(V, edges, queries)
    out, answers = compress(V, edges, A, B, queries, _oracle, maximize, stats)
    assert out.keys() == direct.keys() and len(answers) == len(queries)
    stats["instances"] += 1
    stats["B order two"] += int(len(B) == 2)
    stats["queries"] += len(queries)
    stats["costs"] += len(out)

    def validate(cost, pm):
        assert all(0 <= i < len(edges) for i in pm)
        assert sorted(v for i in pm for v in edges[i][:2]) == sorted(V)
        assert sum(edges[i][2] for i in pm) == cost
        stats["checked witnesses"] += 1

    for cost, pm in out.items():
        validate(cost, pm)
    for query, ref, actual in zip(queries, bits, answers):
        assert ref.keys() == actual.keys()
        for (cost, bit), pm in actual.items():
            validate(cost, pm)
            assert _value(query, pm) == bit


def main():
    rng, stats = Random(10704), Counter()
    for na, nb in ((2, 2), (4, 2), (2, 4), (4, 4), (2, 6)):
        for cells in ((), (1,), (3,), (1, 1)):
            for i in range(4):
                check(*_instance(na, nb, cells, rng, i % 2), rng, stats)
    assert stats["new open bits"] and stats["new closed bits"]
    print(dict(stats))


if __name__ == "__main__":
    main()
