"""Independent counting, rank, flow and graph checks for skew.md."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

import networkx as nx

from layered import contract, layered_flow
from skew import corner, power, sphere, unit, weighted
from transfer_cost import coefficient

SEED = ((0, 0), (0, 3), (1, 0), (1, 2), (1, 4), (2, 0), (2, 3), (4, 0), (4, 1))


def triples(points):
    # The third point contributes its row only. Count each ordered
    # pair of points with a completing row once.
    return len({(x, u, v) for (x, u), (y, v), (z, _) in product(points, repeat=3)
                if x == y and u != v and z-x == v-u})


def count_closed(g):
    """Direct exact matching count with minimum-degree elimination.

    The two shores have separate bit masks. Keep parallel edges distinct.
    """
    n, edges = g.closed()
    nbr = [[] for _ in range(n)]
    for i, j, cost in edges:
        nbr[i].append((1 << j, cost))

    @lru_cache(None)
    def visit(rows, cols, d):
        if rows == 0:
            return int(d == 0)
        candidates = None
        mask = rows
        while mask:
            bit = mask & -mask
            i = bit.bit_length()-1
            choices = [(v, z) for v, z in nbr[i] if v & cols and z <= d]
            if not choices:
                return 0
            if candidates is None or len(choices) < len(candidates):
                best, candidates = bit, choices
            mask ^= bit
        return sum(visit(rows ^ best, cols ^ v, d-z) for v, z in candidates)

    answer = visit((1 << n)-1, (1 << n)-1, g.d)
    visit.cache_clear()
    return answer


def inspect(g, full=False):
    k = len(g.options)
    G = nx.Graph()
    for i, j, w in g.edges:
        assert w in (0, 1)
        G.add_edge(i, g.n+k+j)
    assert len(G) == 2*(g.n+k) and G.number_of_edges() == len(g.edges)
    assert nx.is_connected(G) and max(dict(G.degree()).values()) <= 3
    for block in nx.biconnected_components(G):
        if len(block) > 2:
            assert all(deg == 2 for _, deg in G.subgraph(block).degree())
    _, E = g.closed()
    deg = Counter()
    for i, j, _ in E:
        deg[0, i] += 1
        deg[1, j] += 1
    assert max(deg.values()) <= 3
    if full:
        matrix = coefficient(g.n, k, k, g.edges, g.d, [1]*len(g.edges), bipartite=True)
        assert all(bool(v) == (i == j) for i, row in enumerate(matrix) for j, v in enumerate(row))


def check(g, expected, expanded, full=False):
    k = len(g.options)
    if expanded:
        inspect(g, full)
    else:
        matrix = coefficient(g.n, k, k, g.edges, g.d, [1]*len(g.edges), bipartite=True)
        assert all(bool(v) == (i == j) for i, row in enumerate(matrix) for j, v in enumerate(row))
    _, arcs = contract(g.n, k, k, g.edges)
    walks, _ = layered_flow(g.n, k, k, arcs, g.d)
    assert len(walks) == k
    assert count_closed(g) == expected, (g, expected)


def run():
    totals = Counter()
    for w in range(1, 4):
        grid = list(product(range(w), repeat=2))
        for count in range(1, len(grid)+1):
            for pts in combinations(grid, count):
                total = triples(pts)
                assert (corner(w, pts) is None) == (total == 0)
                check(weighted(w, pts), total, False)
                totals["weighted"] += 1
                totals["nonempty_corner_counts"] += int(total > 0)
                if w <= 2 or count == 3 and (total or pts[0] == (0, 0)):
                    check(unit(w, pts), total, True, full=w <= 2)
                    totals["unit"] += 1
    print("Small grids", dict(totals), flush=True)
    for w, m in ((2, 4), (3, 4), (4, 3), (2, 7), (4, 4)):
        size, pts = sphere(w, m)
        assert corner(size, pts) is None
        assert len(pts)*(1+m*(w-1)**2)**2 >= w**(2*m)
        print("Sphere", w, m, "grid side", size, "points", len(pts))
    size, pts = power(6, SEED, 4)
    assert size == 1296 and len(pts) == 6561 and corner(size, pts) is None
    print("Digit power", size, "points", len(pts), "target", 4*size)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    run()
