"""Exact residues of bipartite perfect matchings, with two different promises.

Each shore is numbered 0..n-1. Edges are (row, column, integer weight).
Witnesses contain original edge indices in row order, including parallel copies.
"""
from itertools import combinations

if __package__:
    from .even_small import _append, _independent, _prime
else:
    from even_small import _append, _independent, _prime


def _graph(n, edges, q):
    if not isinstance(q, int) or q < 1:
        raise ValueError("expected a positive integer modulus")
    E = tuple(edges)
    if not isinstance(n, int) or n < 0 or any(
            not (isinstance(u, int) and 0 <= u < n and
                 isinstance(v, int) and 0 <= v < n and isinstance(w, int))
            for u, v, w in E):
        raise ValueError("invalid weighted bipartite graph")
    return E


def _potentials(adj, omitted, q):
    """For each connected component, start one potential at zero."""
    f = [None] * len(adj)
    for root in range(len(adj)):
        if f[root] is not None:
            continue
        f[root] = 0
        queue = [root]
        for x in queue:
            for y, w, e in adj[x]:
                if e in omitted:
                    continue
                value = (w - f[x]) % q
                if f[y] is None:
                    f[y] = value
                    queue.append(y)
                elif f[y] != value:
                    return None
    return f


def _complete(n, E, allowed, forced):
    """Complete a set of forced edges by alternating-path augmentation."""
    choice = [None] * n
    owner = [None] * n
    locked = set()
    for e in forced:
        u, v, _ = E[e]
        if choice[u] is not None or v in locked:
            return None
        choice[u] = e
        locked.add(v)
    for root in range(n):
        if choice[root] is not None:
            continue
        queue, parent = [root], {root: None}
        for u in queue:
            for v, e in allowed[u]:
                if v in locked:
                    continue
                y = owner[v]
                if y is None:
                    while True:
                        choice[u], owner[v] = e, u
                        if u == root:
                            break
                        u, v, e = parent[u]
                    break
                if y not in parent:
                    parent[y] = u, v, e
                    queue.append(y)
            else:
                continue
            break
        else:
            return None
    return tuple(choice)


def sparse(n, edges, q, s):
    """Find all residues when deleting <= s exceptional edges makes w additive.

    None means no such certificate was found. An empty dictionary certifies
    that the original graph has no perfect matching.
    """
    E = _graph(n, edges, q)
    if not isinstance(s, int) or s < 0:
        raise ValueError("expected a nonnegative exception budget")
    adj = [[] for _ in range(2 * n)]
    for e, (u, v, w) in enumerate(E):
        adj[u].append((n + v, w % q, e))
        adj[n + v].append((u, w % q, e))
    for size in range(min(s, len(E)) + 1):
        for F in combinations(range(len(E)), size):
            omitted = set(F)
            f = _potentials(adj, omitted, q)
            if f is None:
                continue
            # All non-forced exceptional edges are forbidden.
            allowed = [[] for _ in range(n)]
            for e, (u, v, _) in enumerate(E):
                if e not in omitted:
                    allowed[u].append((v, e))
            delta = {e: (E[e][2] - f[E[e][0]] - f[n + E[e][1]]) % q for e in F}
            offset = sum(f) % q
            out = {}
            for count in range(size + 1):
                for forced in combinations(F, count):
                    M = _complete(n, E, allowed, forced)
                    if M is not None:
                        r = (offset + sum(delta[e] for e in forced)) % q
                        out.setdefault(r, M)
            return out
    return None


def _short(n, E, base, q, R, target=None):
    A, owner = [None] * n, [None] * n
    for e in base:
        if not isinstance(e, int) or not 0 <= e < len(E):
            raise ValueError("invalid base edge index")
        u, v, _ = E[e]
        if A[u] is not None or owner[v] is not None:
            raise ValueError("base is not a matching")
        A[u], owner[v] = e, u
    if None in A:
        raise ValueError("base is not perfect")
    if not isinstance(R, int):
        raise ValueError("expected an integer radius")
    if R < 0:
        return {}
    R = min(n, R)
    value = sum(E[e][2] for e in A) % q
    out = {value: tuple(A)}
    if not R or q == 1 or target in out:
        return out
    p = _prime(n)
    vectors = [tuple(pow(u + 1, j, p) for j in range(R)) for u in range(n)]
    starts, moves = [], [[] for _ in range(n)]
    for e, (u, v, w) in enumerate(E):
        if e != A[u]:
            arc = (u, owner[v], e, (w - E[A[u]][2]) % q)
            starts.append(arc)
            moves[u].append(arc)
    # At each length, keep a basis of actual prefixes per (open path, residue).
    families = {(None, value): [(frozenset(), (), {0: 1})]}
    for step in range(1, R + 1):
        nxt, bases = {}, {}
        for (path, value), family in families.items():
            for u, v, e, delta in (starts if path is None else moves[path[1]]):
                root = u if path is None else path[0]
                next_path = None if v == root else (root, v)
                if step == R and next_path is not None:
                    continue
                r = (value + delta) % q
                state = next_path, r
                for used, chosen, vector in family:
                    if u in used:
                        continue
                    consumed = used | {u}
                    if next_path is not None and v in consumed:
                        continue
                    ids = chosen + (e,)
                    if next_path is None and r not in out:
                        M = A.copy()
                        for j in ids:
                            M[E[j][0]] = j
                        out[r] = tuple(M)
                        if len(out) == q or r == target:
                            return out
                    if step < R:
                        W = _append(vector, vectors[u], p)
                        if _independent(bases.setdefault(state, {}), W, p):
                            nxt.setdefault(state, []).append((consumed, ids, W))
        if not nxt:
            break
        families = nxt
    return out


def short(n, edges, base, q, R):
    """Every residue attained by dropping at most R edges of the given PM."""
    return _short(n, _graph(n, edges, q), base, q, R)


def short_exact(n, edges, base, target, R):
    """One PM of exact 0/1 cost target within radius R, or None."""
    E = _graph(n, edges, 1)
    if any(w not in (0, 1) for _, _, w in E):
        raise ValueError("exact costs must be 0 or 1")
    if not isinstance(target, int) or not 0 <= target <= n:
        return None
    return _short(n, E, base, n + 1, R, target).get(target)
