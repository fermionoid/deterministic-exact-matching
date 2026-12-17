"""Run with python3 -B verify_general_threshold.py. Only standard Python is needed."""
from collections import Counter
from itertools import combinations, product
from random import Random

from general_threshold import diagnose, generators
from verify_threshold_lattice import contained, insert


def enumerate_matchings(n, edges):
    """Independent recursion on the first unmatched vertex, including parallel edges."""
    adj = [[] for _ in range(n)]
    for e, (u, v, _) in enumerate(edges):
        adj[u].append((v, e))
        adj[v].append((u, e))

    def search(left, chosen, cost):
        if not left:
            yield cost, tuple(sorted(chosen))
            return
        u = min(left)
        for v, e in adj[u]:
            if v in left:
                yield from search(left-{u, v}, chosen+(e,), cost+edges[e][2])

    return sorted(search(set(range(n)), (), 0))


def bvn_small(n, edges):
    # On <=6 vertices the only fractional extreme point pattern contains
    # two disjoint triangles, each at weight 1/2.
    assert n <= 6
    if n < 6:
        return True
    pairs = {tuple(sorted((u, v))) for u, v, _ in edges}
    for a, b in combinations(range(1, 6), 2):
        left = {0, a, b}
        if all(set(combinations(sorted(side), 2)) <= pairs
               for side in (left, set(range(6))-left)):
            return False
    return True


def check_obstruction(edges, base, failure):
    mate, owner = {}, {}
    for e in base:
        u, v, _ = edges[e]
        mate[u], mate[v] = v, u
        owner[u] = owner[v] = e
    copies = Counter(base+base)
    cost, visited = 0, set()
    for i, (u, v, e) in enumerate(failure.cycle):
        assert u == failure.cycle[i-1][1] and u not in visited
        visited.add(u)
        assert set(edges[e][:2]) == {u, mate[v]} and e not in base
        cost += edges[e][2] - edges[owner[v]][2]
        copies[e] += 1
        copies[owner[v]] -= 1
    assert not visited.intersection(failure.removed)
    if failure.conflict:
        a, b = failure.conflict
        assert mate[a] == b and {a, b} <= visited
    else:
        assert all(mate[u] not in visited for u in visited)
    if failure.reason == "negative cycle":
        assert cost < 0 and not failure.odd_component
    else:
        assert failure.reason == "odd component" and cost >= 0
        odd = failure.odd_component
        assert len(odd) % 2 and all(copies[e] == 1 for e in odd)
        assert set(Counter(v for e in odd for v in edges[e][:2]).values()) == {2}
        assert all(set(edges[e][:2]) & set(edges[odd[i-1]][:2])
                   for i, e in enumerate(odd))


def check(n, edges, counts, all_minima=False):
    truth = enumerate_matchings(n, edges)
    counts["graphs"] += 1
    if not truth:
        assert generators(n, edges, None) is None
        counts["infeasible"] += 1
        return
    for cost, base in truth:
        if cost != truth[0][0]:
            break
        out, bad = diagnose(n, edges, tuple(reversed(base)))
        bvn = n <= 6 and bvn_small(n, edges)
        if bvn:
            counts["BvN <= 6"] += 1
            assert bad is None, (edges, bad)
        if bad is not None:
            assert out is None and bad.conflict
            check_obstruction(edges, base, bad)
            counts[bad.reason] += 1
            out = generators(n, edges, base, max_depth=n//2)
            assert out is not None, (edges, base)
            counts["recovered"] += 1
        else:
            counts["certified"] += 1
            if n <= 6 and not bvn:
                counts["outside BvN <= 6"] += 1
        assert out == sorted(set(out)) and set(out) <= set(truth)
        assert (cost, base) in out
        # Exact integer row operations on homogeneous incidence vectors.
        hnf, i = {}, 0
        for threshold, matching in truth:
            while i < len(out) and out[i][0] <= threshold:
                insert(hnf, out[i][1], len(edges))
                i += 1
            assert contained(hnf, matching, len(edges)), (edges, base, out, matching)
            counts["integer memberships"] += 1
        counts["prefixes"] += len({price for price, _ in truth})
        if not all_minima:
            break


def controls():
    # A rational-rank-only test would accept this odd-parity vector.
    hnf = {}
    for support in ((), (0, 1), (1, 2), (0, 2)):
        insert(hnf, support, 3)
    assert not contained(hnf, (0,), 3)
    assert generators(2, [(0, 1, 0)], ()) is None
    assert generators(4, [(0, 1, 0)], (0, 0)) is None
    parallel = [(0, 1, 7), (1, 0, -5)]
    assert generators(2, parallel, (1,)) == [(-5, (1,)), (7, (0,))]
    out, bad = diagnose(2, parallel, (0,), max_depth=1)
    assert out is None and not bad.conflict
    check_obstruction(parallel, (0,), bad)

    # Two triangles rule out BvN. The selected base and shortest paths in
    # this graph nevertheless only need even projected components.
    triangles = [(0, 1, 0), (1, 2, 0), (2, 0, 0),
                 (3, 4, 0), (4, 5, 0), (5, 3, 0)]
    linked = triangles+[(0, 5, 0), (1, 3, 0), (1, 4, 0), (1, 5, 0), (2, 4, 0)]
    assert not bvn_small(6, linked)
    assert generators(6, linked, (6, 7, 10)) == enumerate_matchings(6, linked)

    # A unique optimum still need not rule out a negative auxiliary cycle.
    base = (1, 4, 6)
    for price, reason in ((0, "odd component"), (1, "negative cycle")):
        graph = triangles+[(0, 3, price)]
        truth = enumerate_matchings(6, graph)
        assert truth == [(price, base)]
        out, bad = diagnose(6, graph, base)
        assert out is None and bad.reason == reason
        check_obstruction(graph, base, bad)
        assert generators(6, graph, base, max_depth=1) == truth
        print(reason, bad)
    twice = graph+[(u+6, v+6, c) for u, v, c in graph]
    both = base+tuple(e+len(graph) for e in base)
    out, bad = diagnose(12, twice, both, max_depth=1)
    assert out is None and len(bad.removed) == 1
    check_obstruction(twice, both, bad)
    assert generators(12, twice, both, max_depth=2) == [(2, both)]


if __name__ == "__main__":
    controls()
    stats, rng = Counter(), Random(1712026)
    check(0, [], stats)
    for n, weights in ((4, (None, -1, 0, 1)), (6, (None, 0))):
        pairs = list(combinations(range(n), 2))
        for table in product(weights, repeat=len(pairs)):
            graph = [(u, v, c) for (u, v), c in zip(pairs, table) if c is not None]
            check(n, graph, stats, all_minima=n == 4)
    print("exhaustive", stats)
    random_stats = Counter()
    for n in (4, 6, 8, 10):
        for j in range(100):
            scale = 10**60 if j % 5 == 0 else 1
            graph = [(i, v, rng.randrange(-6, 7)*scale + i - v)
                     for i, v in combinations(range(n), 2)
                     if (i % 2 == 0 and v == i+1) or rng.randrange(2)]
            u, v, _ = rng.choice(graph)
            graph.append((v, u, rng.randrange(-10, 11)*scale))
            check(n, graph, random_stats, all_minima=True)
    print("random multigraphs", random_stats)
