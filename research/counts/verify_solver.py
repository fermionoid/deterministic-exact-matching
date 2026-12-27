"""Independent black-box checks for solve. See README.md for the seed and coverage."""

import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random

import endpoints
import split_counts
from block_counts import solve

rng = Random(321809)
stats, groups, dimensions = Counter(), Counter(), Counter()


def exact(n, edges):
    # Coefficient bit j records the existence of a completion with j red edges.
    incident = [[] for _ in range(n)]
    for u, v, c in edges:
        incident[u].append((1 << v, c))
        incident[v].append((1 << u, c))

    @lru_cache(None)
    def recurse(mask):
        if not mask:
            return 1
        v = mask.bit_length() - 1
        rest = mask ^ (1 << v)
        answers = 0
        for bit, color in incident[v]:
            if rest & bit:
                answers |= recurse(rest ^ bit) << color
        return answers

    return recurse((1 << n) - 1)


def validate(n, rows, r, result, want):
    got, w = result["yes"], result["witness"]
    if got is not None:
        assert got is want, (n, rows, r, want, result)
    if got:
        assert len(w) == n // 2 and len(set(w)) == len(w)
        assert all(isinstance(i, int) and 0 <= i < len(rows) for i in w)
        assert sorted(u for i in w for u in rows[i][:2]) == list(range(n))
        assert sum(rows[i][2] for i in w) == r
    else:
        assert w is None


def check(tag, n, edges, blocks=None, *, mode="both", targets=None, spectrum=None):
    # Preserve a truth copy, independently shuffle and reverse parallel edges.
    rows = [list(e) for e in edges]
    for e in rows:
        if rng.getrandbits(1):
            e[0], e[1] = e[1], e[0]
    rng.shuffle(rows)
    if spectrum is None:
        spectrum = exact(n, rows)
    if targets is None:
        targets = range(n // 2 + 1)
    for r in targets:
        want = bool((spectrum >> r) & 1)
        for line in [False, True] if mode == "both" else [mode == "line"]:
            case = {"n": n, "r": r, "edges": [e[:] for e in rows]}
            try:
                supplied = None if blocks is None else [(x[:], y[:]) for x, y in blocks]
                result = solve(case, blocks=supplied, line_only=line)
                dim = result["dimension"]
                got = result["yes"]
                if got is None:
                    assert line and dim > 1, result
                validate(n, rows, r, result, want)
            except Exception:
                print("FAILED", tag, json.dumps({"case": case, "blocks": blocks, "line": line}))
                raise
            groups[tag] += 1
            dimensions[dim] += 1
            outcome = "skipped" if got is None else ("yes" if got else "no")
            stats[outcome] += 1
            stats["calls"] += 1
            if dim == 1 and result["matching_calls"] > 1:
                stats["multi_call_line_" + outcome] += 1
            if got:
                stats["witnesses"] += 1


def supply(tag, n, blue, blocks, *, dup=False, **opts):
    red = sorted({tuple(sorted((u, v))) for a, b in blocks for u in a for v in b})
    assert all(u != v for u, v in red)
    edges = [(u, v, 0) for u, v in blue] + [(u, v, 1) for u, v in red]
    if dup and edges:
        edges += rng.choices(edges, k=1 + len(edges) // 3)
    check(tag, n, edges, blocks, **opts)


def cross(u, v):
    return list(product(u, v))


def clique(u):
    return list(combinations(u, 2))


def adversarial():
    # Odd end cliques force odd counts on both bridges. Even ends force even counts.
    for a, b, c in [(3, 6, 3), (3, 5, 4), (4, 4, 4), (3, 4, 5), (5, 4, 5)]:
        n = a + b + c
        u, v, w = list(range(a)), list(range(a, a + b)), list(range(a + b, n))
        for bridge in [[(u, v), (v, w)], [(u, v[:-1]), (v[1:], w)]]:
            supply("parity", n, clique(u) + clique(v) + clique(w), bridge, dup=True)
    # Components K_{m,n} and K_p with prescribed red incidence differences.
    # 2a-b = m-n, a+b+c=r leads to primitive direction (1, 2, -3).
    # 2a-2b-c = m-n, a+b+c=r leads to (1, 3, -4).
    for m, n, p in [(4, 4, 6), (5, 4, 7), (4, 5, 5), (6, 4, 8), (6, 6, 8)]:
        u, v, w = list(range(m)), list(range(m, m + n)), list(range(m + n, m + n + p))
        blue = cross(u, v) + clique(w)
        for ports in [
            [(u[::2], u[1::2]), (v, w), (w[::2], w[1::2])],
            [(u[::2], u[1::2]), (v[::2], v[1::2]), (v, w)],
            [(u, w), (v, w)],
            [(u[::2], u[1::2]), (v[::2], v[1::2])],
        ]:
            for blocks in permutations(ports):
                supply("rational", m + n + p, blue, list(blocks), dup=True)
    # Two independent blue balances, then the red count. Direction (1,2,2,-5).
    u, v, s, t, w = [list(range(i, i + 4)) for i in range(0, 16, 4)] + [list(range(16, 22))]
    blue = cross(u, v) + cross(s, t) + clique(w)
    ports = [(u[:2], u[2:]), (v, s), (t, w), (w[:3], w[3:])]
    for blocks in permutations(ports):
        supply("two_balances", 22, blue, list(blocks), dup=True)
    # Dense red overlaps and reversed redundant ports.
    for n in (6, 8, 10):
        x, y, z = list(range(n // 2)), list(range(n // 2, n)), list(range(n))
        ports = [(x, y), (y, x), (x[:2], y[-2:]), (z[::2], z[1::2])]
        for prefix in range(1, 5):
            supply("duplicate", n, clique(z), ports[:prefix], dup=True)
    print("adversarial", stats, dimensions, flush=True)


def exhaustive():
    pairs = clique(range(4))
    for labels in product(range(4), repeat=6):
        edges = [(a, b, c) for (a, b), val in zip(pairs, labels) for c in range(2) if val >> c & 1]
        check("four_autoblocks", 4, edges, mode="full")
    print("all 4-vertex color masks", stats, flush=True)
    ports = []
    for word in product(range(3), repeat=4):
        a, b = [[j for j in range(4) if word[j] == i] for i in (1, 2)]
        if a and b and min(a) < min(b):
            ports.append((a, b))
    assert len(ports) == 25
    for b1, b2 in combinations_with_replacement(ports, 2):
        for i in range(64):
            blue = [p for j, p in enumerate(pairs) if i >> j & 1]
            supply("overlap4", 4, blue, [b1, b2], mode="line")
    print("all two-block covers on 4 vertices", stats, flush=True)


def generated():
    for _ in range(750):
        n = rng.choice((4, 6, 8, 10, 12, 14))
        q = rng.randrange(6)
        ports = []
        for j in range(q):
            perm = rng.sample(range(n), n)
            a = rng.randrange(1, n)
            b = rng.randrange(1, n - a + 1)
            ports.append((perm[:a], perm[a : a + b]))
        prob = rng.choice((0, 0.05, 0.15, 0.3, 0.5, 0.8, 1))
        blue = [e for e in clique(range(n)) if rng.random() < prob]
        supply("variable", n, blue, ports, dup=True, targets=rng.sample(range(n // 2 + 1), 3))
    for n in range(1, 12, 2):
        check("odd", n, [(i, j, (i + j) % 2) for i, j in clique(range(n))])
    check("empty", 0, [])


def long_line():
    # A separate counting oracle avoids enumerating the 54-vertex powerset.
    # Six K4,4 balances and a terminal K6. If a=0,1,2 pairs are taken in
    # the first half, exactly 2a must cross each of six consecutive links.
    # The terminal clique permits c=0,...,3-a additional red edges.
    pairs = [(list(range(i, i + 4)), list(range(i + 4, i + 8))) for i in range(0, 48, 8)]
    end = list(range(48, 54))
    blue = clique(end) + [e for x, y in pairs for e in cross(x, y)]
    blocks = [(pairs[0][0][::2], pairs[0][0][1::2])]
    blocks += [(y, pairs[i + 1][0] if i < 5 else end) for i, (x, y) in enumerate(pairs)]
    blocks.append((end[::2], end[1::2]))
    expected = sum(1 << (13 * a + c) for a in range(3) for c in range(4 - a))
    for i in range(4):
        if i:
            rng.shuffle(blocks)
        supply("chain54", 54, blue, blocks, dup=True, mode="line", spectrum=expected)


def separators():
    gen = Random(20261214)
    outcomes = Counter()
    for i in range(500):
        n = gen.choice([6, 8, 10, 12, 14])
        cut = gen.sample(range(n), gen.randrange(4))
        side = [gen.randrange(2) for _ in range(n)]
        rows = [
            [u, v, c]
            for u, v in clique(range(n))
            if u in cut or v in cut or side[u] == side[v]
            for c in (0, 1)
            if gen.randrange(4) == 0
        ]
        spectrum = exact(n, rows)
        for r in range(n // 2 + 1):
            for boundary in (cut, None):
                result = split_counts.solve({"n": n, "r": r, "edges": rows}, boundary)
                validate(n, rows, r, result, bool((spectrum >> r) & 1))
                outcomes[result["yes"]] += 1
    print("separator queries", sum(outcomes.values()), outcomes)


def endpoint_tests():
    gen = Random(564031)
    outcomes = Counter()
    for _ in range(400):
        n = gen.choice([4, 6, 8, 10])
        shores = [gen.sample(range(n), gen.randint(1, n // 2)) for _ in range(5)]
        blocks = [
            (u, v) for u, v in combinations(shores, 2) if set(u).isdisjoint(v) and gen.randrange(2)
        ]
        if blocks:
            blocks += gen.choices(blocks, k=1)
        rows = [[i, j, 0] for i, j in clique(range(n)) if gen.randrange(3) == 0]
        rows += [[i, j, 1] for a, b in blocks for i, j in cross(a, b)]
        gen.shuffle(rows)
        spectrum = exact(n, rows)
        for r in range(n // 2 + 1):
            case = {"n": n, "edges": rows, "r": r}
            for cover in (blocks, None):
                result = endpoints.solve(case, blocks=cover, line_only=cover is None)
                if cover is not None:
                    assert result["yes"] is not None
                validate(n, rows, r, result, bool((spectrum >> r) & 1))
                outcomes[result["yes"]] += 1
    print("endpoint queries", sum(outcomes.values()), outcomes)


if __name__ == "__main__":
    adversarial()
    generated()
    exhaustive()
    long_line()
    print("complete", stats, dimensions, groups)
    separators()
    endpoint_tests()
