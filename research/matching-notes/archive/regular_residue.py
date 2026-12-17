"""Sections 71–72. Fixed-modulus PM weights, with an explicit regular-graph bound."""
from fractions import Fraction
from itertools import combinations

if __package__:
    from .mirror_short import short
    from .unweighted import maximum
else:
    from mirror_short import short
    from unweighted import maximum


def _psd(matrix):
    # Test an integer symmetric matrix by exact Schur complements.
    a = [[Fraction(x) for x in row] for row in matrix]
    for i, row in enumerate(a):
        pivot = row[i]
        if pivot < 0:
            return False
        if not pivot:
            if any(row[i + 1:]):
                return False
            continue
        for j in range(i + 1, len(a)):
            if not row[j]:
                continue
            factor = row[j] / pivot
            for k in range(j, len(a)):
                a[j][k] -= factor * row[k]
                a[k][j] = a[j][k]
    return True


def _spectral(adj, d, h, ordinary=False):
    n = len(adj)
    # Replace dI-U by dI-U+11^T on the full space. Only the constant
    # eigenvalue is changed, to n, which is above the required threshold.
    for sign, shift in (((-1, 1),) if ordinary else ((-1, 1), (1, 0))):
        test = [[h * (sign * adj[i][j] + shift) + (h * d - 1 if i == j else 0)
                 for j in range(n)] for i in range(n)]
        if not _psd(test):
            return False
    return True


def _odd_cuts(n, pairs, d):
    # Requires connectivity. Exactly d deletions suffice by padding.
    for cut in combinations(range(len(pairs)), d):
        excluded = set(cut)
        component = list(range(n))
        for e, (u, v) in enumerate(pairs):
            if e in excluded:
                continue
            while component[u] != u:
                u = component[u]
            while component[v] != v:
                v = component[v]
            component[u] = v
        sizes = {}
        for v in range(n):
            while component[v] != v:
                v = component[v]
            sizes[v] = sizes.get(v, 0) + 1
        possible = 1
        for t in sizes.values():
            possible |= possible << t
        if any(possible >> t & 1 for t in range(3, n - 2, 2)):
            return False
    return True


def certificate(n, edges, degree_limit=3, ordinary=False):
    """Return (degree, h) if spectral and nontrivial odd cuts were certified.

    None only rules out this test, never a PM. Input vertices are 0..n-1.
    Edges may have an optional third field. Parallel copies are kept.
    With ordinary=True only test dI-U on the constant orthogonal complement.
    Such a certificate must be used with ordinary_radius, not radius.
    """
    if n < 2 or n % 2:
        return None
    deg = [0] * n
    pairs = []
    for edge in edges:
        u, v = edge[:2]
        if not (0 <= u < n and 0 <= v < n):
            raise ValueError("bad vertex")
        if u != v:
            deg[u] += 1
            deg[v] += 1
            pairs.append((u, v))
    d = deg[0]
    if not (0 < d <= degree_limit) or any(a != d for a in deg):
        return None
    adjacency = [[0] * n for _ in range(n)]
    for u, v in pairs:
        adjacency[u][v] += 1
        adjacency[v][u] += 1
    h = 1
    while h <= n:
        if _spectral(adjacency, d, h, ordinary):
            return (d, h) if _odd_cuts(n, pairs, d) else None
        h *= 2
    return None


def ordinary_radius(n, d, h, q):
    """Three-window bound (7) in ordinary_expansion.md. Requires (1)."""
    if q < 1 or h < 1 or n < 0 or d < 1:
        raise ValueError("invalid parameters")
    if q == 1:
        return 0
    ell = (n + 2).bit_length()
    C = 100 * (d + 1)**3 * (h + 1)**2
    A = 1000 * C * 10000 * (d + 1)**2 * (h + 1)
    C4 = 1000 * C
    B = 0
    for _ in range(q):
        b2 = A * (B + 1)
        b1 = A * (B + 2*b2 + 1)
        a = 3*b2 + 2*(b1 + 4*C4 + 6)
        B += 2*a + 4*C4
        if 9 * B**2 * ell >= n//2:
            return n//2
    K = B + q * (2 + 2*C4) * a
    return min(n//2, 9 * K**2 * ell)


def radius(n, d, h, q):
    """Formula (44). The caller is responsible for supplying a valid certificate."""
    if q < 1 or h < 1 or n < 0 or d < 1:
        raise ValueError("invalid parameters")
    if q == 1:
        return 0
    ell = (n + 2).bit_length()
    C = 100 * (d + 1) ** 3 * (h + 1) ** 2
    A, C4 = 32 * C, 1000 * C
    B = 0
    for _ in range(q):
        b2 = A * (B + 1)
        b1 = A * (B + 2 * b2 + 1)
        a = b1 + b2 + 4 * C4 + 6
        B += 2 * a + 4 * C4
        if 9 * B**2 * ell >= n // 2:
            return n // 2
    # a increases strictly in each round.
    K = B + q * (2 + 2 * C4) * a
    return min(n // 2, 9 * K**2 * ell)


def residues(n, edges, q, base=None, degree_limit=3):
    """Map every attainable residue to a nearest PM. Exact on arbitrary graphs.

    Uses a full-radius fallback. Only the asymptotic bound for fixed modulus,
    fixed regular degree and the stated expansion hypotheses is polynomial.
    """
    if not isinstance(q, int) or q < 1:
        raise ValueError("expected a positive modulus")
    E = tuple(edges)
    if base is None:
        if n > 2 * len(E):
            return {}
        base = maximum(n, E)
        if 2 * len(base) != n:
            return {}
    base = tuple(base)
    cap = n // 2
    if q == 1:
        cap = 0
    elif radius(n, 1, 1, q) < cap:
        # Avoid a costly certification if even the smallest constants
        # could not improve on full search.
        cert = certificate(n, E, degree_limit)
        if cert is not None:
            cap = radius(n, *cert, q)
        if ordinary_radius(n, 1, 1, q) < cap:
            ordinary_cert = certificate(n, E, degree_limit, ordinary=True)
            if ordinary_cert is not None:
                cap = min(cap, ordinary_radius(n, *ordinary_cert, q))
    step = (n + 2).bit_length()
    while step < cap:
        found = short(n, E, base, q, step)
        if len(found) == q:
            return found
        step *= 2
    return short(n, E, base, q, cap)
