"""Finite checks for layered.md. No external graph catalogue or solver.

Compare the layered flow with a separate maximum bipartite matching and the
actual target with permutations. Check all small separators by direct
deletion. The general polynomial thresholds are proved in the notes.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from layered import contract, layered_flow, screen
from reroute import average_conflicts, bad_pair, join


def attainable(n, s, t, edges):
    a = defaultdict(set)
    for i, j, w in edges:
        a[i, j].add(w)
    out = set()
    for x, y in product(range(n, n+s), range(n, n+t)):
        for perm in permutations([*range(n), y]):
            vals = {0}
            for u, v in zip([*range(n), x], perm):
                vals = {v0+w for v0 in vals for w in a[u, v]}
            out.update(vals)
    return out


def independent_rank(n, edges, d):
    """Maximum matching on the uncontracted cost layers, less base size."""
    g = nx.Graph()
    for x, y, w in edges:
        for j in range(d-w+1):
            if (x < n or j == 0) and (y < n or j+w == d):
                g.add_edge(("r", x, j), ("c", y, j+w))
    matching = nx.bipartite.maximum_matching(g, top_nodes=[v for v in g if v[0] == "r"])
    return len(matching)//2-n*(d+1)


def check(n, s, t, edges, costs):
    actual = attainable(n, s, t, edges)
    stat = Counter()
    _, steps = contract(n, s, t, edges)
    for d in costs:
        a = screen(n, s, t, edges, d)
        assert a.flow == len(a.cut) == independent_rank(n, edges, d)
        todo = [(x, 0) for x in range(n, n+s)]
        used = set()
        while todo:
            v, h = todo.pop()
            if (v, h) in used or (v, h) in a.cut:
                continue
            assert h != d or v < n+s
            used.add((v, h))
            todo.extend((e.v, h+e.cost) for e in steps if e.u == v and h+e.cost <= d)
        stat["queries"] += 1
        if a.status == "yes":
            assert d in actual
            sel = [edges[i] for i in a.witness]
            assert len(sel) == n+1 and sum(w for _, _, w in sel) == d
            for h in (0, 1):
                assert len({e[h] for e in sel}) == n+1
                assert set(range(n)).issubset({e[h] for e in sel})
            stat["certified"] += 1
        else:
            assert a.status == "cut"
            stat["cut_yes" if d in actual else "cut_no"] += 1
    return stat


def inputs():
    stat = Counter()
    optional = [e for e in product(range(3), repeat=2) if e != (0, 0)]
    for labels in product([-1, 0, 1], repeat=8):
        edges = [(0, 0, 0)]+[(a, b, w) for (a, b), w in zip(optional, labels) if w >= 0]
        stat.update(check(1, 2, 2, edges, range(3)))
    print("One mandatory vertex per side", dict(stat), flush=True)
    rng, stat = Random(87), Counter()
    for _ in range(180):
        n, s, t = rng.randint(1, 4), rng.randint(1, 4), rng.randint(1, 4)
        edges = [(i, j, 0) for i, j in enumerate(rng.sample(range(n), n))]
        edges += [(i, j, rng.randrange(4)) for i, j in product(range(n+s), range(n+t))
                  if rng.random() < .47]
        rng.shuffle(edges)
        stat.update(check(n, s, t, edges, range(6)))
    print("Permuted and parallel inputs", dict(stat), flush=True)


def pivot(seed=200):
    rng = Random(seed)
    total = tight = gains = 0
    for _ in range(250):
        n, q, s, t = rng.randint(1, 6), rng.randint(1, 3), 5, 5
        # q new fixed starts and ends. Guarantee a feasible zero linkage.
        a = n+q
        u = [(i, i, 0) for i in range(n)]
        u += [(i, j, w) for i, j in product(range(a+s), range(a+t))
              if rng.random() < .22 for w in [rng.randrange(3)]]
        p = rng.sample(range(a), a)
        u.extend((i, j, 0) for i, j in enumerate(p))
        sub = [(i-q*(i >= a), j-q*(j >= a), w)
               for i, j, w in u if not n <= i < a and not n <= j < a]
        for d in range(4):
            sizes = []
            for size, graph in ((a, u), (n, sub)):
                _, steps = contract(size, s, t, graph)
                rank = len(layered_flow(size, s, t, steps, d)[0])
                assert rank == independent_rank(size, graph, d)
                sizes.append(rank)
            assert sizes[0] >= sizes[1]-q*(d+1)
            total += 1
            tight += int(sizes[0] == sizes[1]-q*(d+1))
            gains += int(sizes[0] > sizes[1])
    print("Pivot comparisons", total, "tight", tight, "strict increases", gains)


def exhaustive_pair(n, arcs, p, q, k):
    for a in range(1, k):
        for cut in map(set, combinations(range(n), a)):
            for z in set(p) & set(q) & cut:
                seen = set(p[:p.index(z)])-cut
                prev = None
                while prev != seen:
                    prev = set(seen)
                    seen.update(v for u, v in arcs if u in prev and v not in cut)
                if seen.isdisjoint(q[q.index(z)+1:]):
                    return True
    return False


def pairs(seed=765):
    rng = Random(seed)
    count = choices = 0
    for _ in range(350):
        n = rng.randrange(3, 11)
        paths = [tuple(rng.sample(range(n), rng.randint(1, n))) for _ in range(6)]
        arcs = set(e for p in paths for e in zip(p, p[1:]))
        for p, q in permutations(paths[:3], 2):
            for k in (2, 3, 4):
                assert exhaustive_pair(n, arcs, p, q, k) == bad_pair(n, arcs, p, q, k)
                count += 1
        groups = [[(p,) for p in paths[i:i+3]] for i in (0, 3)]
        expected = average_conflicts(n, arcs, groups)
        answer = join(n, arcs, groups)
        if expected < 1:
            assert answer is not None
            choices += 1
        if answer is not None:
            idx, result = answer
            selected = [g[i][0] for g, i in zip(groups, idx)]
            for pos in (0, -1):
                assert sorted(p[pos] for p in result) == sorted(p[pos] for p in selected)
            assert all(e in arcs for p in result for e in zip(p, p[1:]))
            flat = [v for p in result for v in p]
            assert len(flat) == len(set(flat))
    print("Ordered path and deletion checks", count, "choices with expectation below 1", choices)


def circular(n):
    """Every nonempty cycle packing on the odd ring has odd red count,
    except the all-blue full cycle. Subset DP only as a separate check.
    """
    data = {0: {0}}
    for i in range(n):
        new = defaultdict(set)
        for mask, sums in data.items():
            for delta in (0, 1, 2):
                bit = 1 << ((i+delta) % n)
                if mask & bit == 0:
                    new[mask | bit].update(x+int(delta == 1) for x in sums)
        data = new
    return data[(1 << n)-1]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    inputs()
    pivot()
    pairs()
    for m in range(3, 202, 2):
        assert circular(m) == {0, *range(1, m+1, 2)}
    print("Odd rings, 3 through 201, all spectra verified")
