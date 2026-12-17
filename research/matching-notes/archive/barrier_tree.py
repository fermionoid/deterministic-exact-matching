"""Barrier decomposition of a connected matching-covered graph.

The input is promised to have a perfect matching containing each edge.
Only ordinary cardinality matching is used. Weights never affect a split.
"""
from itertools import combinations

if __package__:
    from .unweighted import maximum
else:
    from unweighted import maximum


def _project(n, edges, clusters):
    """Recover all crossing IDs, including parallel copies, from the input."""
    owner = [None] * n
    for i, C in enumerate(clusters):
        for v in C:
            owner[v] = i
    adj = [set() for C in clusters]
    ids = []
    for e, (u, v, _) in enumerate(edges):
        x, y = owner[u], owner[v]
        if x != y:
            ids.append(e)
            adj[x].add(y)
            adj[y].add(x)
    return adj, tuple(ids)


def _bipartite(adj):
    side = {0: 0}
    queue = [0]
    ok = True
    for x in queue:
        for y in adj[x]:
            if y not in side:
                side[y] = 1 - side[x]
                queue.append(y)
            elif side[y] == side[x]:
                ok = False
    if len(side) != len(adj):
        raise ValueError("expected a connected graph")
    return ok


def _split(adj):
    """Return a barrier X and the odd components after its removal, or None."""
    n = len(adj)
    V = set(range(n))
    pairs = [(a, b) for a in range(n) for b in sorted(adj[a]) if a < b]
    for x, y in combinations(range(n), 2):
        # A PM through xy certifies the deletion already.
        if y in adj[x]:
            continue
        rest = V - {x, y}
        E = [(a, b) for a, b in pairs if a in rest and b in rest]
        size = len(maximum(n, E))
        if 2 * size == n - 2:
            continue
        if 2 * size != n - 4:
            raise ValueError("expected a matching-covered graph")
        # Gallai-Edmonds on the graph minus x and y. D consists of vertices
        # missed by at least one maximum matching; A is its open neighborhood.
        D = {v for v in rest if len(maximum(n, (e for e in E if v not in e))) == size}
        A = set().union(*(adj[v] for v in D)) & (rest - D)
        X = A | {x, y}
        # G-X has |X| odd components. In a connected matching-covered
        # graph no even component can remain, and X has no internal edge.
        if D != V - X or any(adj[v] & X for v in X):
            raise ValueError("a barrier has forbidden incident edges")
        components = []
        while D:
            start = min(D)
            D.remove(start)
            component = [start]
            for v in component:
                new = adj[v] & D
                D -= new
                component.extend(new)
            components.append(tuple(sorted(component)))
        if len(components) != len(X) or any(len(C) % 2 == 0 for C in components):
            raise ValueError("invalid odd components of a barrier")
        return tuple(sorted(X)), components
    return None


def pieces(n, E):
    """Return a list of (kind, clusters, ids) for the Section 102 tree.

    Vertices are numbered 0..n-1. E is the original loopless list of
    undirected triples (u,v,color). The graph must be connected and each
    edge must occur in a PM. These promises are not exhaustively checked.
    Every clusters tuple partitions the original vertices into odd sets.
    Every nonsingleton has exactly one complementary cluster elsewhere.
    """
    E = tuple(E)
    if not isinstance(n, int) or n < 2 or n % 2:
        raise ValueError("expected positive even order")
    if any(not (0 <= u < n and 0 <= v < n and u != v and c in (0, 1))
           for u, v, c in E):
        raise ValueError("expected loopless 0/1 edges on 0..n-1")
    V = frozenset(range(n))
    stack = [tuple(frozenset([v]) for v in range(n))]
    result = []
    while stack:
        clusters = stack.pop()
        adj, ids = _project(n, E, clusters)
        if _bipartite(adj):
            result.append(("bipartite", clusters, ids))
            continue
        cut = _split(adj)
        if cut is None:
            result.append(("bicritical", clusters, ids))
            continue
        X, components = cut
        unions = tuple(frozenset().union(*(clusters[i] for i in C)) for C in components)
        torso = tuple(clusters[i] for i in X) + unions
        _, ids = _project(n, E, torso)
        result.append(("bipartite", torso, ids))
        for C, U in reversed(list(zip(components, unions))):
            # A single local vertex can already stand for an older cut.
            # Recursing on such a component would duplicate that cut.
            if len(C) > 1:
                stack.append(tuple(clusters[i] for i in C) + (V - U,))
    return result
