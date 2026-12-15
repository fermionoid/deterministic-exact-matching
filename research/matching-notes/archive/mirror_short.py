"""Section 64. Perfect matching residues near a base in an undirected graph."""
if __package__:
    from .even_small import _append, _independent, _prime
    from .mirror_residue import sparse
else:
    from even_small import _append, _independent, _prime
    from mirror_residue import sparse


def _search(n, E, A, q, R, target=None):
    if not isinstance(n, int) or n < 0 or n % 2:
        raise ValueError("expected a nonnegative even vertex count")
    if not isinstance(q, int) or q <= 0:
        raise ValueError("expected a positive integer modulus")
    if not isinstance(R, int):
        raise ValueError("expected an integer radius")
    if any(not (isinstance(u, int) and 0 <= u < n and
                isinstance(v, int) and 0 <= v < n and isinstance(w, int))
           for u, v, w in E):
        raise ValueError("invalid weighted graph")
    mate, pair = [-1] * n, [-1] * n
    for i, e in enumerate(A):
        if not isinstance(e, int) or not 0 <= e < len(E):
            raise ValueError("invalid base edge index")
        u, v, _ = E[e]
        if u == v or mate[u] != -1 or mate[v] != -1:
            raise ValueError("base is not a matching")
        mate[u], mate[v] = v, u
        pair[u] = pair[v] = i
    if -1 in mate:
        raise ValueError("base is not perfect")
    if R < 0:
        return {}
    R = min(R, len(A))
    value = sum(E[e][2] for e in A) % q
    out = {value: tuple(sorted(A))}
    if not R or q == 1 or target in out:
        return out

    p = _prime(len(A))
    columns = [tuple(pow(i + 1, j, p) for j in range(R)) for i in range(len(A))]
    starts, moves = [], [[] for _ in range(n)]
    fixed = set(A)
    for e, (u, v, w) in enumerate(E):
        if e in fixed or u == v:
            continue
        for x, y in ((u, v), (v, u)):
            arc = (x, mate[y], e, (w - E[A[pair[x]]][2]) % q)
            moves[x].append(arc)
            # A new alternating cycle can be traversed in either direction.
            if x == u:
                starts.append(arc)

    # A state consists of an optional open path (root, end) and the residue.
    # Departing from x consumes the whole base pair of x. A valid suffix
    # wedges nontrivially with at least one prefix in the retained basis.
    families = {(None, value): [(0, (), {0: 1})]}
    for step in range(1, R + 1):
        bases, nxt = {}, {}
        for (path, value), family in families.items():
            for x, z, e, delta in (starts if path is None else moves[path[1]]):
                root = x if path is None else path[0]
                next_path = None if z == root else (root, z)
                if step == R and next_path is not None:
                    continue
                r = (value + delta) % q
                state = next_path, r
                i = pair[x]
                for used, chosen, vector in family:
                    if used & (1 << i):
                        continue
                    consumed = used | (1 << i)
                    if next_path is not None and consumed & (1 << pair[z]):
                        continue
                    ids = chosen + (e,)
                    if next_path is None and r not in out:
                        unchanged = (a for j, a in enumerate(A) if not consumed & (1 << j))
                        out[r] = tuple(sorted(ids + tuple(unchanged)))
                        if r == target or len(out) == q:
                            return out
                    if step < R:
                        W = _append(vector, columns[i], p)
                        if _independent(bases.setdefault(state, {}), W, p):
                            nxt.setdefault(state, []).append((consumed, ids, W))
        if not nxt:
            break
        families = nxt
    return out


def short(n, edges, base, q, R):
    """Map each attainable total weight mod q within distance R to a nearest PM.

    Vertices are 0..n-1. Edges are (u, v, integer weight). Loops are ignored.
    Base and output matchings use original edge IDs, including parallel copies.
    Distance is the number of base edges omitted. A negative radius gives {}.
    """
    return _search(n, tuple(edges), tuple(base), q, R)


def decide(n, edges, base, q, r):
    """Return one PM of total weight r mod q, or None. Intended for fixed q."""
    if not isinstance(n, int) or n < 0 or n % 2:
        raise ValueError("expected a nonnegative even vertex count")
    if not isinstance(q, int) or q <= 0 or not isinstance(r, int):
        raise ValueError("expected a positive modulus and an integer target")
    E, A = tuple(edges), tuple(base)
    target = r % q
    scale = (n + 2).bit_length()
    s = 1
    while True:
        R = min(len(A), s * scale)
        near = _search(n, E, A, q, R, target)
        if target in near:
            return near[target]
        if R == len(A):
            return None
        # Missing from a bounded search is inconclusive. A sparse certificate
        # lists every residue for its divisor, so only that exclusion is final.
        for d in range(q, 1, -1):
            if q % d == 0:
                exact = sparse(n, E, d, s)
                if exact is not None and target % d not in exact:
                    return None
        s += 1
