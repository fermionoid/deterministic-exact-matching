"""Finite checks for solid.md. Standard library, no graph catalog or CAS."""
from collections import Counter
from itertools import product
from math import prod

from solid import (adjacency, bits, certificate, edge_list, fractional_obstruction,
                   layers, matchings)
from verify_toric import core


def bipartite(graph):
    colors = {}
    for i in range(len(graph)):
        if i in colors:
            continue
        colors[i] = 0
        stack = [i]
        while stack:
            u = stack.pop()
            for j in bits(graph[u]):
                if j in colors:
                    if colors[j] == colors[u]:
                        return False
                else:
                    colors[j] = 1 - colors[u]
                    stack.append(j)
    return True


def check_table():
    rows = []
    for n, graphs in enumerate(layers(8)):
        if not n or n % 2:
            continue
        count = Counter(graphs=len(graphs))
        for g in graphs:
            edges = edge_list(g)
            if next(matchings(n, edges), None) is None:
                continue
            count["has_pm"] += 1
            if fractional_obstruction(g) is not None:
                continue
            count["bvn"] += 1
            count["nonbipartite"] += int(not bipartite(g))
            k, d, diag = certificate(n, edges)
            assert diag == [1]*d, (g, edges, k, d, diag)
            if d:
                count["relations"] += 1
                context = certificate(n, edges, triples=False)[2]
                if len(context) < d:
                    count["rank_gap"] += 1
                elif prod(context) > 1:
                    count["index_gap"] += 1
        rows.append(count)
        print(n, dict(count))
    assert [r["bvn"] for r in rows] == [1, 6, 76, 4649]
    return rows


def mobius(n):
    assert n % 4 == 0 and n >= 8
    return ([(i, (i+1) % n) for i in range(n)]
            + [(i, i+n//2) for i in range(n//2)])


def check_controls():
    for n in (8, 12, 16):
        edges = mobius(n)
        assert fractional_obstruction(adjacency(n, edges)) is None
        k, d, diag = certificate(n, edges)
        assert diag == [1]*d
        print(f"Mobius ladder {n} vertices, {k} matchings, nullity {d}")
    for d in (4, 5, 7):
        edges = sorted(core(d))
        n = 2*d + 2
        obstruction = fractional_obstruction(adjacency(n, edges))
        assert obstruction is not None
        # The signed relation in unbounded.md is nonzero. No permitted
        # generator exists on these supports outside the theorem's scope.
        assert certificate(n, edges) == (2*d, 1, [])
        print(f"Outside the class, G_{d}, obstruction {obstruction}")
    edges = list(product(range(4), range(4, 8)))
    k, d, diag = certificate(8, edges, triples=False)
    assert k == 24 and d == len(diag) == 14 and prod(diag) == 2
    assert certificate(8, edges) == (24, 14, [1]*14)
    print("K4,4 rank 14 in both checks, indices 2 and 1")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions to run this check.")
    check_table()
    check_controls()
