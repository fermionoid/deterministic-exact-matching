"""Successive red counts from changes in vertex colors, see endpoint_motion.md.

Uses NetworkX for ordinary perfect matching. All IDs refer to original edges.
"""
from functools import lru_cache
from itertools import combinations, permutations, product

import networkx as nx


def _chosen(n, edges, nodes, allowed, maximize=None):
    graph = nx.Graph()
    graph.add_nodes_from(nodes)
    if len(graph) % 2:
        return None
    for i, (u, v, c) in enumerate(edges):
        if u != v and u in graph and v in graph and allowed(c, u, v):
            w = c if maximize else -c
            if not graph.has_edge(u, v) or graph[u][v]['weight'] < w:
                graph.add_edge(u, v, id=i, weight=w)
    m = nx.max_weight_matching(graph, maxcardinality=True)
    if 2*len(m) != len(graph):
        return None
    return tuple(sorted(graph[u][v]['id'] for u, v in m))


def _arrangements(edges):
    # First edge in fixed position and orientation. Every abstract pairing
    # forming one cycle is covered once (reverse tours identified).
    for others in permutations(edges[1:]):
        for signs in product((1, -1), repeat=len(others)):
            tour = (edges[0],)+tuple(e[::s] for e, s in zip(others, signs))
            yield tuple((e[1], f[0]) for e, f in zip(tour, tour[1:]+tour[:1]))


def _cannot_split(pairing, red):
    # A split is equivalent to a nontrivial union of gap pairs with a
    # red perfect matching both inside and on its complement.
    @lru_cache(None)
    def possible(vertices):
        if not vertices:
            return True
        u, *rest = vertices
        return any((u, v) in red and possible(tuple(x for x in rest if x != v))
                   for v in rest)

    full = (1 << len(pairing))-1
    for mask in range(1, full, 2):
        a = tuple(sorted(x for i, p in enumerate(pairing) if mask >> i & 1 for x in p))
        b = tuple(sorted(x for i, p in enumerate(pairing) if not mask >> i & 1 for x in p))
        if possible(a) and possible(b):
            return False
    return True


def obstruction(n, edges, color, k, filters=True):
    """Return a size-k unsplittable pair plus marks, or None if none exists."""
    if k <= 0:
        raise ValueError("positive k required")
    pairs = sorted({tuple(sorted((u, v))) for u, v, c in edges
                    if c == color and u != v})
    red = set(pairs) | {(v, u) for u, v in pairs}
    vertices = frozenset(range(n))
    for e in combinations(pairs, k):
        support = frozenset(x for edge in e for x in edge)
        if len(support) != 2*k:
            continue
        marks = ()
        if filters:
            if _chosen(n, edges, vertices-support, lambda *args: True) is None:
                continue
            # Check whether each selected edge has an endpoint that can
            # simultaneously take the other color in a second matching.
            for marks in product(*e):
                marked = set(marks)
                if _chosen(n, edges, vertices, lambda c, u, v:
                           c != color or (u not in marked and v not in marked)) is not None:
                    break
            else:
                continue
        for f in _arrangements(e):
            if _cannot_split(f, red):
                return e, f, marks
    return None


def certified_bound(n, edges, *, filters=True, stop_at_full_radius=False):
    for h in range(n//2+1):
        if stop_at_full_radius and 4*h*(2*h-1) >= n:
            # Broader than the successor search. There is no need to compute
            # a sharper certificate once every vertex subset must be tested.
            return n//2, 1
        for color in (1, 0):
            if obstruction(n, edges, color, h+1, filters) is None:
                return h, color
    raise AssertionError


def red_endpoints(edges, witness):
    return frozenset(x for i in witness if edges[i][2] for x in edges[i][:2])


def successor(n, edges, previous, h):
    """Caller must supply a valid upper bound h. Return (weight,witness) or None."""
    vertices = frozenset(range(n))
    old = red_endpoints(edges, previous)
    x = len(old)//2
    radius = min(n, 4*h*max(0, 2*h-1))
    # Ordered by the exact net gain, with no cost ambiguity.
    for delta in range(1, min(h, n//2-x)+1):
        for lost in range(1+min(len(old), len(vertices-old)-2*delta, radius//2-delta)):
            for remove in combinations(sorted(old), lost):
                for add in combinations(sorted(vertices-old), lost+2*delta):
                    new = old.difference(remove).union(add)
                    a = _chosen(n, edges, new, lambda c, u, v: c == 1)
                    if a is None:
                        continue
                    b = _chosen(n, edges, vertices-new, lambda c, u, v: c == 0)
                    if b is not None:
                        return x+delta, tuple(sorted(a+b))
    return None


def spectrum(n, edges, *, filters=True, stats=None):
    if n < 0:
        raise ValueError("negative size")
    edges = tuple(edges)
    if any(not (0 <= u < n and 0 <= v < n and c in (0, 1))
           for u, v, c in edges):
        raise ValueError("invalid edge")
    low = _chosen(n, edges, range(n), lambda *args: True)
    if low is None:
        return {}
    high = _chosen(n, edges, range(n), lambda *args: True, True)
    x = len(red_endpoints(edges, low))//2
    y = len(red_endpoints(edges, high))//2
    ans = {x: low, y: high}
    if y-x <= 1:
        return ans
    h, color = certified_bound(n, edges, filters=filters, stop_at_full_radius=True)
    if stats is not None:
        stats.update(h=h, color=color)
    while x+1 < y:
        new = successor(n, edges, ans[x], h)
        if new is None or not x < new[0] <= y:
            raise ArithmeticError("missing certified successor")
        x, witness = new
        ans[x] = witness
    return ans
