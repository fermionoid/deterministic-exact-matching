"""Integer assignment duals and unit vertex flow for span_matching.py.

Standard library only. The flow returns both actual disjoint paths and a
minimum hitting set, allowing deletion of endpoints and length-zero paths.
"""
from collections import defaultdict
from dataclasses import dataclass


@dataclass(frozen=True)
class Dual:
    value: int
    rows: tuple
    cols: tuple
    ids: tuple


def assignment(n, edges, sign=1):
    """Hungarian algorithm. Minimize sign-weight, keeping original edge IDs."""
    if sign not in (1, -1):
        raise ValueError("sign must be +/-1")
    if not n:
        return Dual(0, (), (), ())
    M = max((abs(w) for i, j, w in edges), default=0)
    absent = (2*n+1)*(M+1)
    cost = [[absent]*(n+1) for _ in range(n+1)]
    ids = {}
    for eid, (i, j, w) in enumerate(edges):
        if sign*w < cost[i+1][j+1]:
            cost[i+1][j+1] = sign*w
            ids[i, j] = eid
    a, b = [0]*(n+1), [0]*(n+1)
    match, before = [0]*(n+1), [0]*(n+1)
    for row in range(1, n+1):
        match[0] = row
        j = 0
        active = set()
        slack = [None]*(n+1)
        while match[j]:
            active.add(j)
            i = match[j]
            best = None
            for h in range(1, n+1):
                if h in active:
                    continue
                z = cost[i][h]-a[i]-b[h]
                if slack[h] is None or z < slack[h]:
                    slack[h], before[h] = z, j
                if best is None or slack[h] < slack[best]:
                    best = h
            step = slack[best]
            for h in range(n+1):
                if h in active:
                    a[match[h]] += step
                    b[h] -= step
                else:
                    slack[h] -= step
            j = best
        while j:
            match[j] = match[before[j]]
            j = before[j]
    if any(cost[match[j]][j] == absent for j in range(1, n+1)):
        return None
    chosen = tuple(sorted(ids[match[j]-1, j-1] for j in range(1, n+1)))
    value = sum(a[1:])+sum(b[1:])
    if (sum(sign*edges[i][2] for i in chosen) != value or
            any(a[i+1]+b[j+1] > sign*w for i, j, w in edges)):
        raise ArithmeticError("primal and dual disagree")
    return Dual(value, tuple(a[1:]), tuple(b[1:]), chosen)


def matching(rows, allowed):
    """Maximum bipartite matching via augmenting paths."""
    left, right = {}, {}
    for root in rows:
        queue, seen = [root], set()
        parent = {}
        found = None
        for u in queue:
            for v in allowed.get(u, ()):
                if v in seen:
                    continue
                seen.add(v)
                parent[v] = u
                if v not in right:
                    found = v
                    break
                queue.append(right[v])
            if found is not None:
                break
        while found is not None:
            i = parent[found]
            old = left.get(i)
            left[i], right[found] = found, i
            found = old
    return left, right


def _walk(adj, start, end):
    """Path if one exists, and the full reachable set on failure."""
    seen, todo = {start: None}, [start]
    for v in todo:
        for w, room in adj[v].items():
            if room and w not in seen:
                seen[w] = v
                todo.append(w)
                if w == end:
                    path = [w]
                    while path[-1] != start:
                        path.append(seen[path[-1]])
                    return path[::-1], None
    return None, seen.keys()


def linkage(vertices, arcs, sources, sinks):
    """Flow after splitting nonnegative integer vertices into even/odd copies."""
    V = set(vertices)
    U, W = V.intersection(sources), V.intersection(sinks)
    if not U or not W:
        return (), ()
    capacity = defaultdict(dict)
    def add(i, j, value):
        capacity[i][j] = value
        capacity[j].setdefault(i, 0)

    big = len(V)+1
    for v in sorted(V):
        add(2*v, 2*v+1, 1)
    for v in sorted(U):
        add(-1, 2*v, big)
    for v in sorted(W):
        add(2*v+1, -2, big)
    for u, v in arcs:
        if u != v and u in V and v in V:
            add(2*u+1, 2*v, big)
    residual = {u: dict(row) for u, row in capacity.items()}
    size = 0
    while True:
        path, reached = _walk(residual, -1, -2)
        if path is None:
            break
        size += 1
        for i, j in zip(path, path[1:]):
            residual[i][j] -= 1
            residual[j][i] += 1
    cut = tuple(sorted(v for v in V if 2*v in reached and 2*v+1 not in reached))
    used = {i: {j: c-residual[i][j] for j, c in row.items() if residual[i][j] < c}
            for i, row in capacity.items()}
    paths = []
    for _ in range(size):
        p, _ = _walk(used, -1, -2)
        if p is None:
            raise ArithmeticError("unexpected flow decomposition")
        for i, j in zip(p, p[1:]):
            used[i][j] -= 1
        paths.append(tuple(v//2 for v in p[1:-1:2]))
    if len(cut) != size:
        raise ArithmeticError("cut and packing sizes differ")
    return tuple(paths), cut
