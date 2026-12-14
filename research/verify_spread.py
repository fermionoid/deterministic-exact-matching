"""Finite checks independent of the counting lemma in spread.md.

Menger's side is evaluated by maximum flow. The matching side uses an
enumeration oracle, including every failed candidate against each hit.
"""
from collections import Counter
from itertools import permutations, product
from random import Random

import networkx as nx

from spread import _complete
from test_spread import check


def contact_grid(rows, cols):
    """Distinct leaves at the ends of otherwise intersecting routes."""
    p, q = len(rows), len(cols)
    n = p*q+2*(p+q)
    rails = [[i*q+j for j in row] for i, row in enumerate(rows)]
    rails += [[i*q+j for i in col] for j, col in enumerate(cols)]
    paths = [[p*q+2*i]+path+[p*q+2*i+1] for i, path in enumerate(rails)]
    blue = [(a, b, 0) for path in paths for a, b in zip(path, path[1:])]
    red = [(path[-1], path[0], 1) for path in paths]
    return n, blue, red


def independent_flow(n, blue, chosen):
    g = nx.DiGraph()
    for i in range(n):
        g.add_edge(2*i, 2*i+1, capacity=1)
    for i, j, _ in blue:
        g.add_edge(2*i+1, 2*j, capacity=n+1)
    for t, s, _ in chosen:
        g.add_edge(-1, 2*s, capacity=n+1)
        g.add_edge(2*t+1, -2, capacity=n+1)
    return nx.maximum_flow_value(g, -1, -2, flow_func=nx.algorithms.flow.edmonds_karp)


def grids():
    totals = Counter()
    forced = 0
    for rows in product(permutations(range(3)), repeat=2):
        for cols in product(permutations(range(2)), repeat=3):
            n, blue, red = contact_grid(rows, cols)
            lifted = {e: e for e in blue+red+[(x, x, 0) for x in range(n)]}
            works = set()
            for i, j in product(range(2), range(3)):
                a, b = red[i], red[2+j]
                f = independent_flow(n, blue, [a, b])
                matching = _complete(n, lifted, [(a,), (b,)])
                assert (f == 2) == (matching is not None)
                if f == 2:
                    works.add((i, j))
            totals[len(works)] += 1
            # The earlier row in the column orders, the later column
            # in the row orders. Precisely this crossing is bypassed.
            for j, l in permutations(range(3), 2):
                if cols[j] == cols[l] and all(r.index(j) < r.index(l) for r in rows):
                    assert (cols[j][0], l) in works
                    forced += 1
            if rows[0] == rows[1]:
                assert works
    assert sum(totals.values()) == 288
    print("2 x 3 crossing orders by number of linkable choices", sorted(totals.items()))
    print("Ordered rectangles with the predicted linkage", forced)


def exhaustive():
    totals = Counter()
    for labels in product((-1, 0, 1), repeat=9):
        edges = [(i//3, i % 3, w) for i, w in enumerate(labels) if w != -1]
        totals.update(check(3, edges, range(4)))
    assert sum(totals.values()) == 4*3**9
    print("All 3 x 3 simple red-blue graphs, every target", sorted(totals.items()))


def larger():
    rng = Random(1802139)
    totals = Counter()
    for n in range(4, 8):
        for _ in range(36):
            edges = [(i, j, rng.randrange(-3, 5)) for i, j in product(range(n), repeat=2)
                     if i == j or rng.randrange(3) == 0]
            totals.update(check(n, edges, range(-5, 8)))
    print("144 signed graphs, thirteen targets each", sorted(totals.items()))


if __name__ == '__main__':
    grids()
    larger()
    exhaustive()
