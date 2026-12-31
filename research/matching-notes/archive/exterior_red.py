"""Deterministic exact matching with k red edges and blue crossing rank rho.

In the supplied vertex order, give red edges the signed exterior products
of two moment-curve columns. Only the top coefficient can use exactly k
red edges. Enumerating the row space of the blue crossing matrix handles
the remaining signs. The bit time is 2**O(k+rho) times a polynomial.

Ring elements are sparse dicts mapping row subsets (bit masks) to integers.
Only even degrees occur, so this subring is commutative.
"""
from functools import lru_cache
from itertools import combinations


@lru_cache(maxsize=65536)
def _sign(left, right):
    """Sign of sorting the two concatenated, disjoint increasing subsets."""
    parity = 0
    while left:
        bit = left & -left
        parity ^= bin(right & (bit-1)).count("1") & 1
        left ^= bit
    return 1-2*parity


def _add(out, x, scale=1):
    for mask, value in x.items():
        z = out.get(mask, 0) + scale*value
        if z:
            out[mask] = z
        else:
            out.pop(mask, None)


def _multiply_add(out, x, y):
    """Accumulate x wedge y. The destination does not alias an operand."""
    if len(y) == 1 and 0 in y:
        _add(out, x, y[0])
        return
    for a, u in x.items():
        for b, v in y.items():
            if not a & b:
                key = a | b
                z = out.get(key, 0) + _sign(a, b)*u*v
                if z:
                    out[key] = z
                else:
                    out.pop(key, None)


def _red(i, j, k):
    """Upper triangular entry (-1)**(i+j) z_i wedge z_j for i < j."""
    x = [(i+1)**h for h in range(2*k)]
    y = [(j+1)**h for h in range(2*k)]
    s = 1-2*((i+j) & 1)
    return {(1 << a) | (1 << b): s*(x[a]*y[b]-x[b]*y[a])
            for a, b in combinations(range(2*k), 2)}


def _crossing(blue):
    """Alternating elimination over F_2, returning diagonal and row basis.

    For every blue edge subset x, its crossing parity is
    diagonal.x + sum((rows[2i].x)*(rows[2i+1].x)) modulo two.
    """
    H = [0]*len(blue)
    for i, (u, v) in enumerate(blue):
        for j in range(i):
            a, b = blue[j]
            if u < a < v < b or a < u < b < v:
                H[i] |= 1 << j
                H[j] |= 1 << i
    rows = []
    diagonal = 0
    for i in range(len(H)):
        if not H[i]:
            continue
        j = (H[i] & -H[i]).bit_length()-1
        u, v = H[i], H[j]
        rows.extend((u, v))
        diagonal ^= u & v
        # Subtract u v^T + v u^T. Rows and columns i,j become zero.
        for t in range(len(H)):
            if (u >> t) & 1:
                H[t] ^= v
            if (v >> t) & 1:
                H[t] ^= u
    return diagonal, rows


def _signings(diagonal, rows):
    """Enumerate the affine row space, starting at diagonal."""
    x = diagonal
    yield x
    for j in range(1, 1 << len(rows)):
        x ^= rows[(j & -j).bit_length()-1]
        yield x


def _pfaffian(n, entries):
    """Compute Pf(A) by traces, with entries (i,j,form) for i<j.

    J has consecutive blocks [[0,1],[-1,0]]. With T=JA the polynomial
    Pf(J+xA) is the square root of det(I-xT) with constant term 1.
    Logarithmic differentiation gives the exact integer divisions below.
    """
    T = [{} for _ in range(n)]
    for i, j, form in entries:
        _add(T[i ^ 1].setdefault(j, {}), form, 1 if i & 1 else -1)
        _add(T[j ^ 1].setdefault(i, {}), form, -1 if j & 1 else 1)
    power = T
    traces = [{}]
    coefficients = [{0: 1}]
    for d in range(1, n//2+1):
        trace = {}
        for i, row in enumerate(power):
            _add(trace, row.get(i, {}))
        traces.append(trace)
        total = {}
        for j in range(1, d+1):
            _multiply_add(total, coefficients[d-j], traces[j])
        assert all(v % (2*d) == 0 for v in total.values())
        coefficients.append({s: -v//(2*d) for s, v in total.items()})
        if d < n//2:
            nxt = [{} for _ in range(n)]
            for i, row in enumerate(power):
                for j, a in row.items():
                    for z, b in T[j].items():
                        _multiply_add(nxt[i].setdefault(z, {}), a, b)
            power = nxt
    return coefficients[-1]


def _recover(n, weighted, full):
    """Laplace expansion, keeping the signing and all original forms fixed."""
    remaining = list(range(n))
    prefix = {0: 1}
    answer = []
    while remaining:
        first = remaining[0]
        for i, j, form, e in weighted:
            if i != first:
                continue
            trial = {}
            _multiply_add(trial, prefix, form)
            if not trial:
                continue
            rest = [v for v in remaining if v != first and v != j]
            rank = {v: t for t, v in enumerate(rest)}
            smaller = [(u, v, f, idx) for u, v, f, idx in weighted
                       if u in rank and v in rank]
            suffix = _pfaffian(len(rest), ((rank[u], rank[v], f)
                                            for u, v, f, _ in smaller))
            # The Laplace sign is immaterial when testing for nonzero.
            if sum(a * suffix.get(full ^ s, 0) * _sign(s, full ^ s)
                   for s, a in trial.items()):
                remaining, prefix, weighted = rest, trial, smaller
                answer.append(e)
                break
        else:
            raise AssertionError("nonzero Pfaffian term had no continuation")
    return tuple(answer)


def find(n, edges, k, order=None):
    """Return original edge IDs of a perfect matching with k red edges, or None.

    Vertices are 0..n-1. Edges are (u,v,red_bit). Parallel copies keep their
    own IDs. Loops are ignored. order lists vertices from first to last.
    """
    if not isinstance(n, int) or n < 0 or not isinstance(k, int):
        raise ValueError("invalid order or target")
    order = list(range(n) if order is None else order)
    if len(order) != n or set(order) != set(range(n)):
        raise ValueError("order must be a permutation of the vertices")
    pos = {v: i for i, v in enumerate(order)}
    blue, red = [], []
    for e, (u, v, bit) in enumerate(edges):
        if u not in pos or v not in pos or bit not in (0, 1):
            raise ValueError("invalid colored edge")
        if u != v:
            i, j = sorted((pos[u], pos[v]))
            (red if bit else blue).append((i, j, e))
    if n % 2 or not 0 <= k <= n//2 or len(red) < k or len(blue) < n//2-k:
        return None
    if not n:
        return ()
    if k == n//2:
        blue = []
    diagonal, rows = _crossing([(i, j) for i, j, _ in blue])
    reds = [(i, j, _red(i, j, k), e) for i, j, e in red] if k else []
    full = (1 << (2*k))-1
    for mask in _signings(diagonal, rows):
        weighted = reds + [(i, j, {0: 1-2*((mask >> t) & 1)}, e)
                           for t, (i, j, e) in enumerate(blue)]
        pf = _pfaffian(n, ((i, j, f) for i, j, f, _ in weighted))
        if pf.get(full, 0):
            return _recover(n, weighted, full)
    return None
