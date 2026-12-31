"""Section 77 and ordinary_expansion.md, Section 8: all targets, given one blue and two red perfect matchings.

The input need not supply the decomposition. Loops are ignored. Other graphs
use the exact fallback in regular_middle; the general worst case is exponential.
"""
from collections import Counter

if __package__:
    from .exterior_red import find
    from .regular_middle import _cycles, _cost, _full, solve as general
    from .regular_residue import certificate, ordinary_radius as radius
    from .mirror_short import short
else:
    from exterior_red import find
    from regular_middle import _cycles, _cost, _full, solve as general
    from regular_residue import certificate, ordinary_radius as radius
    from mirror_short import short


def _decompose(n, E):
    """Return base IDs and vertex orders where the corresponding color is noncrossing."""
    red = [[] for _ in range(n)]
    blue, order_blue = [], []
    for e, (u, v, w) in enumerate(E):
        if u == v:
            continue
        if w:
            red[u].append((v, e))
            red[v].append((u, e))
        else:
            blue.append(e)
            order_blue.extend([u, v])
    if sorted(order_blue) != list(range(n)) or any(len(row) != 2 for row in red):
        return None
    base_red, order_red, used = [], [], set()
    for root in range(n):
        if root in used:
            continue
        u, previous, length = root, -1, 0
        while u not in used:
            used.add(u)
            order_red.append(u)
            v, current = next(item for item in red[u] if item[1] != previous)
            if not length % 2:
                base_red.append(current)
            previous, u = current, v
            length += 1
        if length % 2:
            return None
    return (tuple(blue), order_blue), (tuple(base_red), order_red)


def _block(edges, ids, blocked):
    for e in ids:
        blocked.update(edges[e][:2])


def _positive_batch(adj, E, current, protected, q, bound):
    """Get a positive multiple of q as the sum of at most q disjoint moves."""
    forbidden = set(protected)
    previous, paths, total = {0: 0}, [], 0
    for gain, path in _cycles(adj, E, current, bound, forbidden):
        if gain <= 0:
            continue
        paths.append(path)
        _block(E, path, forbidden)
        total = (total + gain) % q
        if total in previous:
            return paths[previous[total]:]
        previous[total] = len(paths)
    return None


def _bridge(adj, E, base, start, target, q, bound, supply, stats):
    blocked, current = set(), set(start)
    _block(E, set(base) - current, blocked)
    counts, table = Counter(), {0: None}
    goal = target - _cost(E, current)
    if goal < 0:
        return None
    if not goal:
        return tuple(sorted(current))
    for gain, path in _cycles(adj, E, base, supply, blocked):
        if gain <= 0 or counts[gain] == supply:
            continue
        counts[gain] += 1
        _block(E, path, blocked)
        stats["reserved"] += 1
        for v in list(table):
            if v + gain <= supply:
                table.setdefault(v + gain, (v, path))
        if goal in table:
            break
    while goal not in table:
        batch = _positive_batch(adj, E, current, blocked, q, bound)
        if batch is None:
            return None
        for path in batch:
            current.symmetric_difference_update(path)
        stats["batches"] += 1
        goal = target - _cost(E, current)
        if goal < 0:
            return None
    while goal:
        goal, path = table[goal]
        current.symmetric_difference_update(path)
    return tuple(sorted(current))


def solve(n, edges, r, stats=None):
    """Find a perfect matching with exactly r red edges, using original IDs."""
    E = tuple(edges)
    if stats is None:
        stats = {}
    stats.update(batches=0, reserved=0, method="trivial")
    if not isinstance(n, int) or n < 0 or not isinstance(r, int):
        raise ValueError("invalid vertex count or target")
    if n % 2 or r < 0 or r > n // 2 or n > 2 * len(E):
        return None
    if not n:
        return ()
    adj = [[] for _ in range(n)]
    for e, (u, v, w) in enumerate(E):
        if not (isinstance(u, int) and isinstance(v, int) and 0 <= u < n
                and 0 <= v < n and isinstance(w, int) and w in (0, 1)):
            raise ValueError("invalid edge")
        if u != v:
            adj[u].append((v, e))
            adj[v].append((u, e))
    parts = _decompose(n, E)
    if parts is None:
        stats["method"] = "general"
        return general(n, E, r)
    reverse = 2 * r > n // 2
    base, order = parts[int(reverse)]
    if reverse:
        E = tuple((u, v, 1-w) for u, v, w in E)
        r = n // 2 - r
    if not r:
        return base
    checked, cert = False, None
    ell = (n + 2).bit_length()
    for j in range(1, n + 1):
        bound = min(j * ell, n // 2)
        supply = min((j + 1)**2 * ell, n // 2)
        if bound == n // 2:
            stats["method"] = "full"
            return _full(adj, E, r)
        for q in range(1, j + 1):
            start = base if q == 1 else short(n, E, base, q, bound).get(r % q)
            if start is None:
                if radius(n, 3, 1, q) <= bound:
                    if not checked:
                        checked = True
                        cert = certificate(n, E, ordinary=True)
                    if cert and radius(n, *cert, q) <= bound:
                        stats["method"] = "residue exclusion"
                        return None
                continue
            answer = _bridge(adj, E, base, start, r, q, bound, supply, stats)
            if answer is not None:
                stats["method"] = "bridge"
                return answer
        if r <= bound:
            if n <= 36:
                stats["method"] = "small"
                return _full(adj, E, r)
            stats["method"] = "endpoint"
            return find(n, E, r, order)
    raise AssertionError("full search always terminates")
