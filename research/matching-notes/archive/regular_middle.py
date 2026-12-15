"""Section 76. Deterministic signed cycle selection for exact matching.

Exact for any finite undirected 0/1 multigraph. The polynomial bound is
only for the regular expanding family and interior targets of ordinary_expansion.md, Section 7.
"""
from collections import Counter

if __package__:
    from .unweighted import maximum
    from .regular_residue import certificate, ordinary_radius as radius
    from .mirror_short import short
else:
    from unweighted import maximum
    from regular_residue import certificate, ordinary_radius as radius
    from mirror_short import short


def _cost(edges, matching):
    return sum(edges[i][2] for i in matching)


def _cycles(adj, edges, base, R, blocked):
    """Simple alternating cycles, one orientation from the smallest vertex.

    Each yielded item gives the signed weight change and the XOR edge set.
    The caller may grow blocked between items. The DFS checks for that.
    """
    n = len(adj)
    mate, old = [-1] * n, [-1] * n
    for i in base:
        u, v, _ = edges[i]
        mate[u], mate[v] = v, u
        old[u] = old[v] = i
    for root in range(n):
        if root in blocked or mate[root] < root:
            continue
        stack = [(root, (), {root, mate[root]}, 0)]
        while stack:
            x, path, seen, gain = stack.pop()
            if seen & blocked:
                continue
            take = old[x]
            for v, new in adj[x]:
                if new == take or v in blocked or seen & blocked:
                    continue
                delta = gain + edges[new][2] - edges[take][2]
                if v == mate[root]:
                    yield delta, path + (take, new)
                elif (v not in seen and min(v, mate[v]) > root
                      and len(path) + 2 < 2 * R):
                    stack.append((mate[v], path + (take, new),
                                  seen | {v, mate[v]}, delta))


def _approach(adj, edges, start, r, R, stats):
    """Strictly move toward a crossing. A failed local search proves nothing."""
    base = set(start)
    value = _cost(edges, start)
    direction = 1 if value < r else -1
    while direction * (r - value) > 0:
        for delta, path in _cycles(adj, edges, base, R, set()):
            if direction * delta > 0:
                base.symmetric_difference_update(path)
                value += delta
                stats["toward"] += 1
                break
        else:
            return None
    return tuple(sorted(base))


def _adjust(adj, edges, base, r, R, stats):
    goal = r - _cost(edges, base)
    if not goal:
        return tuple(sorted(base))
    blocked, counts, parent = set(), Counter(), {0: None}
    B = 6 * (R + 1)**2
    for delta, path in _cycles(adj, edges, base, R, blocked):
        if not delta or counts[delta] >= B:
            continue
        counts[delta] += 1
        stats["reserved"] += 1
        for e in path:
            blocked.update(edges[e][:2])
        for val in list(parent):
            parent.setdefault(val + delta, (val, path))
        if goal in parent:
            result = set(base)
            while goal:
                goal, flip = parent[goal]
                result.symmetric_difference_update(flip)
                stats["flips"] += 1
            return tuple(sorted(result))
    return None


def _full(adj, E, r):
    """At full radius only, use a subset DP. Bit j means j red edges."""
    full = (1 << len(adj)) - 1
    table, stack = {0: 1}, [full]
    while stack:
        mask = stack.pop()
        if mask in table:
            continue
        u = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << u)
        options = [(rest ^ (1 << v), E[e][2]) for v, e in adj[u] if rest >> v & 1]
        values = 0
        for child, red in options:
            if child not in table:
                stack.extend((mask, child))
                break
            values |= table[child] << red
        else:
            table[mask] = values
    if not table[full] >> r & 1:
        return None
    matching, mask = [], full
    while mask:
        u = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << u)
        for v, e in adj[u]:
            if not rest >> v & 1 or r < E[e][2]:
                continue
            child = rest ^ (1 << v)
            if table[child] >> (r - E[e][2]) & 1:
                matching.append(e)
                r -= E[e][2]
                mask = child
                break
        else:
            raise AssertionError("missing DP witness")
    return tuple(sorted(matching))


def solve(n, edges, r, stats=None):
    """Return a tuple of original edge indices, or None if no target PM exists."""
    E = tuple(edges)
    if not isinstance(n, int) or n < 0 or not isinstance(r, int):
        raise ValueError("expected an integer order and target")
    if n > 2 * len(E):
        if stats is not None:
            stats.update(toward=0, reserved=0, flips=0, method="trivial")
        return None
    adj = [[] for _ in range(n)]
    for i, (u, v, w) in enumerate(E):
        if not (isinstance(u, int) and isinstance(v, int) and 0 <= u < n
                and 0 <= v < n and isinstance(w, int) and w in (0, 1)):
            raise ValueError("invalid colored edge")
        if u != v:
            adj[u].append((v, i))
            adj[v].append((u, i))
    if stats is None:
        stats = {}
    stats.update(toward=0, reserved=0, flips=0, method="trivial")
    if n % 2 or r < 0 or 2 * r > n:
        return None
    start = maximum(n, E)
    if len(start) * 2 != n:
        return None
    if _cost(E, start) == r:
        return start
    degree = max(map(len, adj))
    ell = (n + 2).bit_length()
    cert, checked = None, False
    for j in range(1, n + 1):
        R = min(n // 2, j * ell)
        if R == n // 2:
            stats["method"] = "full"
            return _full(adj, E, r)
        if degree > j + 2:
            continue
        base = _approach(adj, E, start, r, R, stats)
        if base is None:
            continue
        if _cost(E, base) == r:
            stats["method"] = "toward"
            return base
        for q in range(1, j + 1):
            if q == 1:
                near = base
            else:
                near = short(n, E, base, q, R).get(r % q)
            if near is None:
                if radius(n, 1, 1, q) <= R:
                    if not checked:
                        cert = certificate(n, E, degree_limit=degree, ordinary=True)
                        checked = True
                    if cert is not None and radius(n, *cert, q) <= R:
                        stats["method"] = "residue exclusion"
                        return None
                continue
            result = _adjust(adj, E, near, r, R, stats)
            if result is not None:
                stats["method"] = "corrected"
                return result
    raise AssertionError("unreachable: full radius always terminates")
