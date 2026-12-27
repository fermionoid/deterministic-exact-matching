"""Check the layered family in stress.md, using only the Python standard library."""

import argparse
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations


def transfers(r):
    """(row layer, column layer, red), including the blue diagonal blocks."""
    for i in range(r + 2):
        yield i, i, 0
    yield 0, 1, 1
    yield 1, 0, 0
    yield 0, 2, 1
    for i in range(2, r + 1):
        yield i, i + 1, 1
    yield r + 1, 0, 1


def instance(r, variant="complete"):
    if type(r) is not int or r < 2 or r % 2:
        raise ValueError("the layer width must be an even integer >= 2")
    if variant not in ("complete", "holes", "hub"):
        raise ValueError("unknown variant")
    m = r * (r + 2) + int(variant == "hub")
    edges = [
        [x * r + i, m + y * r + j, red]
        for x, y, red in transfers(r)
        for i in range(r)
        for j in range(r)
        if not (variant == "holes" and x == y and (i + 1) % r == j)
        if variant != "hub" or i == j
    ]
    if variant == "hub":
        edges.append([m - 1, 2 * m - 1, 0])
        for i in range(r):
            edges.extend([[i, 2 * m - 1, 0], [m - 1, m + i, 0]])
    return {"n": 2 * m, "r": m // 2, "edges": edges}


def matching(edges):
    return len({u for u, _, _ in edges}) == len({v for _, v, _ in edges}) == len(edges)


def pin_bounds(r, pins):
    """Spectrum from the proposed inequalities for a partial matching."""
    m = r * (r + 2)
    counts = Counter((u // r, (v - m) // r) for u, v, _ in pins)
    a0 = max(counts[0, 1], counts[1, 0])
    b0 = max(counts[x, y] for x, y, _ in transfers(r) if x != y and 1 not in (x, y))
    cap = r - max(counts[i, i] for i in range(2, r + 2))
    return {
        a + (r + 1) * b
        for a in range(a0, r - counts[1, 1] + 1)
        for b in range(b0, min(cap, r - counts[0, 0] - a) + 1)
    }


def enumerate_pms(case):
    """List actual edge sets without grouping equal rows or columns."""
    m = case["n"] // 2
    edges = [tuple(e) for e in case["edges"]]
    adj = [[e for e in edges if e[0] == i] for i in range(m)]
    left = set(range(m))
    seen = set()

    def visit(M):
        if not left:
            yield tuple(M)
            return
        u = min(left, key=lambda i: sum(v not in seen for _, v, _ in adj[i]))
        left.remove(u)
        for edge in adj[u]:
            if edge[1] not in seen:
                seen.add(edge[1])
                yield from visit(M + [edge])
                seen.remove(edge[1])
        left.add(u)

    yield from visit([])


def check_tiny():
    case = instance(2)
    edges = [tuple(e) for e in case["edges"]]
    spectra = {}
    total = 0
    for M in enumerate_pms(case):
        total += 1
        weight = sum(e[2] for e in M)
        for h in range(3):
            for pins in combinations(M, h):
                spectra.setdefault(frozenset(pins), set()).add(weight)
    checked = 0
    for h in range(3):
        for pins in combinations(edges, h):
            if matching(pins):
                exact = spectra.get(frozenset(pins), set())
                assert exact and exact == pin_bounds(2, pins)
                checked += 1
    print(f"r=2: {total} perfect matchings, {checked} pin sets of size 0 to 2")


def check_hub(r):
    """For each PM, contract matched pairs and visit all simple directed cycles."""
    case = instance(r, "hub")
    edges = list(map(tuple, case["edges"]))
    by_edge = {e: set() for e in edges}
    gains = set()
    total = 0
    for M in enumerate_pms(case):
        total += 1
        cost = sum(c for u, v, c in M)
        mate = {v: u for u, v, _ in M}
        blue_red = {u: c for u, _, c in M}
        adj = [[] for _ in M]
        for e in M:
            by_edge[e].add(cost)
        for u, v, red in edges:
            if mate[v] != u:
                adj[u].append((mate[v], red - blue_red[u]))

        def cycles(start, u, seen, gain, adj=adj):
            for v, delta in adj[u]:
                if v == start:
                    gains.add(abs(gain + delta))
                elif v > start and v not in seen:
                    cycles(start, v, seen | {v}, gain + delta)

        for i in range(len(M)):
            cycles(i, i, {i}, 0)
    assert total == 3**r + r * 3 ** (r - 1)
    assert gains - {0} == {1, r, r + 1}
    assert set.union(*by_edge.values()) == pin_bounds(r, ())
    for values in by_edge.values():
        assert values and max(min(values) % (r + 1), max(values) % (r + 1)) <= 1
    print(f"Hub r={r}: {total} perfect matchings, nonzero gains {sorted(gains - {0})}")


def grouped_spectrum(case, r, pins):
    """Use column multiplicities, without assuming a flow or endpoint formula."""
    m = case["n"] // 2
    adj = [set() for _ in range(m)]
    for u, v, red in case["edges"]:
        adj[u].add(((v - m) // r, red))
    fixed = {u for u, _, _ in pins}
    rows = [choices for u, choices in enumerate(adj) if u not in fixed]
    left = [r] * (r + 2)
    for _, v, _ in pins:
        left[(v - m) // r] -= 1
    last = [-1] * len(left)
    for i, options in enumerate(rows):
        for j, _ in options:
            last[j] = i
    closing = [[] for _ in range(len(rows) + 1)]
    for j, i in enumerate(last):
        closing[i + 1].append(j)

    @lru_cache(maxsize=None)
    def go(i, remaining):
        if any(remaining[j] for j in closing[i]):
            return 0
        if i == len(rows):
            return 1
        bits = 0
        for j, red in rows[i]:
            if remaining[j]:
                next_state = list(remaining)
                next_state[j] -= 1
                bits |= go(i + 1, tuple(next_state)) << red
        return bits

    raw = go(0, tuple(left)) << sum(red for _, _, red in pins)
    return {w for w in range(m + 1) if (raw >> w) & 1}


def witness(r, short, long):
    """Route a whole index through a cycle, using diagonal edges elsewhere."""
    m = r * (r + 2)
    assert short.isdisjoint(long)
    move = {(x, y): red for x, y, red in transfers(r)}
    edges = set()
    for i in range(r):
        cycle = [0, 1] if i in short else ([0] + list(range(2, r + 2)) if i in long else [])
        shift = dict(zip(cycle, cycle[1:] + cycle[:1]))
        for x in range(r + 2):
            y = shift.get(x, x)
            edges.add((r * x + i, m + r * y + i, move[x, y]))
    return edges


def check_width(r):
    case = instance(r)
    m = case["n"] // 2
    edges = set(map(tuple, case["edges"]))
    assert len(edges) == (2 * r + 5) * r * r
    representatives = [()] + [((r * x, m + r * y, c),) for x, y, c in transfers(r)]
    for pins in representatives:
        exact = grouped_spectrum(case, r, pins)
        assert exact and exact == pin_bounds(r, pins)
        for w in (min(exact), max(exact)):
            assert w % (r + 1) <= len(pins)

    h = (r + 3) // 4
    first, second = set(range(h)), set(range(h, r // 2))
    low = witness(r, first, set())
    high = witness(r, second, set(range(r)) - second)
    target = witness(r, first | second, set(range(r // 2, r)))
    for M in (low, high, target):
        assert len(M) == m and matching(M) and M <= edges
    for M, indices, optimum in [(low, first, min), (high, second, max)]:
        pins = {(i, m + r + i, 1) for i in indices}
        assert pins <= M and len(pins) <= h
        assert sum(e[2] for e in M) == optimum(grouped_spectrum(case, r, pins))
    assert target <= low | high and sum(e[2] for e in target) == case["r"]
    holes = set(map(tuple, instance(r, "holes")["edges"]))
    assert low | high | target <= holes
    if r >= 4:
        neighbors = [set() for _ in range(2 * m)]
        for u, v, _ in holes:
            neighbors[u].add(v)
            neighbors[v].add(u)
        assert len(set(map(frozenset, neighbors))) == 2 * m
    print(
        f"r={r}: {m} pairs, target {case['r']}, {len(representatives)} zero/one-pin "
        f"types, witness at h={h}"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=int, metavar="R", help="write one oracle-format instance")
    parser.add_argument("--variant", choices=["complete", "holes", "hub"], default="complete")
    args = parser.parse_args()
    if args.emit is not None:
        print(json.dumps(instance(args.emit, args.variant)))
    else:
        check_tiny()
        for width in (2, 4, 6, 8):
            check_width(width)
        for width in (4, 6):
            check_hub(width)
