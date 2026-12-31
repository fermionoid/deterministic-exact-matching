"""Edmonds' maximum-cardinality matching for loopless or loopy multigraphs.

The graph is undirected. Each free-root search scans each adjacency list at
most once and contracts at most n blossoms in O(n) time each. The total cost
is O(m + n**3) word operations and O(n + min(m, n**2)) auxiliary space.
"""
from collections import deque


def maximum(n, edges):
    """Return a tuple of original edge indices in a maximum matching.

    Vertices are numbered 0..n-1. Accept (u, v) or (u, v, w), ignoring w,
    self-loops, and all but the first copy of each unordered pair.
    """
    if not isinstance(n, int) or n < 0:
        raise ValueError("expected a nonnegative vertex count")
    adj = [{} for _ in range(n)]
    for e, edge in enumerate(edges):
        if len(edge) not in (2, 3):
            raise ValueError("expected (u, v) or (u, v, w)")
        u, v = edge[:2]
        if not (isinstance(u, int) and isinstance(v, int) and
                0 <= u < n and 0 <= v < n):
            raise ValueError("invalid vertex index")
        if u != v and v not in adj[u]:
            adj[u][v] = adj[v][u] = e

    mate = [-1] * n

    def augment(root):
        parent = [-1] * n
        base = list(range(n))
        outer = [False] * n
        outer[root] = True
        queue = deque([root])

        def ancestors(x):
            while True:
                b = base[x]
                yield b
                if b == root:
                    return
                x = parent[mate[b]]

        def contract(u, v):
            # The outer-to-outer edge closes an odd cycle. Redirect the
            # parent links on both arms so augmentation expands it implicitly.
            path = set(ancestors(u))
            common = next(b for b in ancestors(v) if b in path)
            merged = set()
            for x, child in ((u, v), (v, u)):
                while base[x] != common:
                    y = mate[x]
                    merged.update((base[x], base[y]))
                    parent[x] = child
                    x, child = parent[y], y
            for x in range(n):
                if base[x] in merged:
                    base[x] = common
                    if not outer[x]:
                        outer[x] = True
                        queue.append(x)

        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if base[u] == base[v] or mate[u] == v:
                    continue
                if outer[v]:
                    contract(u, v)
                elif parent[v] == -1:
                    parent[v] = u
                    if mate[v] == -1:
                        while v != -1:
                            x = parent[v]
                            old = mate[x]
                            mate[v], mate[x] = x, v
                            v = old
                        return
                    outer[mate[v]] = True
                    queue.append(mate[v])

    # A failed root stays impossible to augment. Later augmentations only
    # enlarge the covered set. If they ever covered that root, their net
    # symmetric difference would already give an augmenting path from it.
    for u in range(n):
        if mate[u] == -1:
            augment(u)
    return tuple(adj[u][v] for u, v in enumerate(mate) if u < v)
