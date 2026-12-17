"""Deterministic single-exponential algorithm for an even subgraph of size k.

Every vertex has even degree in the chosen edge set. Components and closed
trails may share vertices. Only repeated edges are forbidden.
"""

from math import isqrt


def _prime(m):
    """Find a prime strictly larger than the number of edges."""
    p = m + 1
    while any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        p += 1
    return p


def _append(vector, column, p):
    """Right exterior multiplication, in the basis indexed by row subsets."""
    out = {}
    for mask, a in vector.items():
        for j in reversed(range(len(column))):
            bit = 1 << j
            if mask & bit:
                a = -a
            else:
                key = mask | bit
                out[key] = (out.get(key, 0) + a * column[j]) % p
    return {key: x for key, x in out.items() if x}


def _independent(basis, vector, p):
    """Insert into a normalized echelon basis without modifying the witness."""
    row = vector.copy()
    while row:
        pivot = max(row)
        coeff = row[pivot]
        if pivot not in basis:
            inv = pow(coeff, -1, p)
            basis[pivot] = {j: x * inv % p for j, x in row.items()}
            return True
        for j, x in basis[pivot].items():
            y = (row.get(j, 0) - coeff * x) % p
            if y:
                row[j] = y
            else:
                row.pop(j, None)
    return False


def small(n, E, k):
    """Return k original edge indices inducing even degrees, or None.

    E lists edges (u, v) of a loopless undirected graph on range(n).
    Parallel edges have distinct indices and can form a two-edge trail.
    The order of endpoints does not matter. No connectedness is required.
    """
    m = len(E)
    if k < 0 or k > m:
        return None
    if k == 0:
        return ()
    if k < 2:
        return None

    adj = [[] for _ in range(n)]
    for e, (u, v) in enumerate(E):
        adj[u].append((e, v))
        adj[v].append((e, u))
    if k > m - k and all(len(row) % 2 == 0 for row in adj):
        omit = small(n, E, m - k)
        if omit is None:
            return None
        skip = set(omit)
        return tuple(e for e in range(m) if e not in skip)

    p = _prime(m)
    columns = [tuple(pow(e + 1, j, p) for j in range(k)) for e in range(m)]
    # None denotes any collection of completed trails. An open trail is
    # recorded only by (start, current). Each restart may choose either
    # orientation of its entire closed trail, so one per first edge suffices.
    families = {None: [((), {0: 1})]}
    starts = [(e, u, v) for e, (u, v) in enumerate(E)]
    for length in range(1, k + 1):
        nxt, bases = {}, {}
        for state, family in families.items():
            if state is None:
                if k == length:
                    continue
                moves = starts
            else:
                s, t = state
                moves = ((e, s, v) for e, v in adj[t])
            for e, s, v in moves:
                end = None if s == v else (s, v)
                if length == k and end is not None:
                    continue
                basis = bases.setdefault(end, {})
                for ids, vector in family:
                    if e in ids:
                        continue
                    if length == k:
                        return ids + (e,)
                    extended = _append(vector, columns[e], p)
                    # Any legal suffix of length k-length gives a linear
                    # functional nonzero on at least one retained vector.
                    if _independent(basis, extended, p):
                        nxt.setdefault(end, []).append((ids + (e,), extended))
        if not nxt:
            return None
        families = nxt
    return None
