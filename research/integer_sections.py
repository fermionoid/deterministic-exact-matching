"""Exact low-dimensional integer search with an integer separation oracle.

Only Python integer and rational arithmetic. The implementation enumerates
vertices from the cuts it has actually received. It is intended for small
affine dimensions. See profiles.md for the size bounds and the application.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, floor, gcd, lcm


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def plus(a, b, scale=1):
    return tuple(x+scale*y for x, y in zip(a, b, strict=True))


def times(k, a):
    return tuple(k*x for x in a)


def eye(d):
    return tuple(tuple(int(i == j) for j in range(d)) for i in range(d))


def transpose(rows):
    return tuple(zip(*rows, strict=True))


def matvec(A, x):
    return tuple(dot(row, x) for row in A)


def image(c, A, z):
    return plus(c, matvec(A, z))


def rref(rows, width):
    """Reduced rational rows with pivots sought only in the first width columns."""
    a = [tuple(map(F, row)) for row in rows]
    indices = []
    for j in range(width):
        r = len(indices)
        p = next((i for i in range(r, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[p], a[r] = a[r], times(1/a[p][j], a[p])
        for i in range(len(a)):
            if i != r and a[i][j]:
                a[i] = plus(a[i], a[r], -a[i][j])
        indices.append(j)
        if len(indices) == len(a):
            break
    return tuple(a[:len(indices)]), tuple(indices)


def inverse(A):
    d = len(A)
    aug, piv = rref([tuple(v)+e for v, e in zip(A, eye(d))], d)
    return tuple(v[d:] for v in aug) if len(piv) == d else None


def as_int(v):
    if any(x != int(x) for x in v):
        raise ArithmeticError("expected integral coordinates")
    return tuple(map(int, v))


def _bezout(a, b):
    x, y, u, v = 1, 0, 0, 1
    while b:
        k, r = divmod(a, b)
        a, b = b, r
        x, u, y, v = u, x-k*u, v, y-k*v
    return (a, x, y) if a >= 0 else (-a, -x, -y)


def unimodular(a):
    """Return g and columns of U with aU = (g,0,...,0), g >= 0."""
    cols = list(eye(len(a)))
    g = a[0]
    for i, b in enumerate(a[1:], 1):
        if not b:
            continue
        h, x, y = _bezout(g, b)
        A, B = cols[0], cols[i]
        cols[0] = plus(times(x, A), B, y)
        cols[i] = plus(times(-b//h, A), B, g//h)
        g = h
    if g < 0:
        g, cols[0] = -g, times(-1, cols[0])
    return g, tuple(cols)


def slice_map(y, differences, total):
    """Parametrize the rational slice by a subset of the profile coordinates."""
    rows = list(differences)
    weight = next((v for v in rows if sum(v)), None)
    if weight is not None:
        rows.remove(weight)
        y = plus(y, weight, F(total-sum(y), sum(weight)))
        rows = [plus(v, weight, -F(sum(v), sum(weight))) for v in rows]
    elif sum(y) != total:
        return None
    basis, pivots = rref(rows, len(y))
    origin = tuple(y)
    for j, v in zip(pivots, basis):
        origin = plus(origin, v, -y[j])
    return origin, tuple(zip(*basis)) if basis else ((),)*len(y), pivots


def integer_map(c, A, d):
    """Intersect an affine graph over d integral controls with the integral lattice.

    Return a parametrization of all integral outputs. Input controls occur
    as actual output coordinates. The integrality constraints of the other
    rows are imposed as congruences, including the non-coprime case.
    """
    D = lcm(1, *(x.denominator for row in A for x in row), *(x.denominator for x in c))
    x0, cols = (0,)*d, eye(d)
    for a, b in zip(A, c):
        scaled = as_int(times(D, a))
        coeff = tuple(dot(scaled, col) % D for col in cols)
        rhs = (-int(D*b)-dot(scaled, x0)) % D
        if not any(coeff):
            if rhs:
                return None
            continue
        g, U = unimodular(coeff)
        k = gcd(g, D)
        if rhs % k:
            return None
        step = D//k
        r = (rhs//k * pow(g//k, -1, step)) % step
        rows = transpose(cols)
        cols = tuple(matvec(rows, t) for t in U)
        x0 = plus(x0, cols[0], r)
        cols = (times(step, cols[0]),)+cols[1:]
    return (as_int(image(c, A, x0)),
            tuple(as_int(tuple(dot(a, v) for v in cols)) for a in A))


def _gram(cols):
    stars, norm, mus = [], [], []
    for v in cols:
        b = tuple(map(F, v))
        mu = []
        for w, t in zip(stars, norm):
            factor = dot(v, w)/t
            mu.append(factor)
            b = plus(b, w, -factor)
        stars.append(b)
        norm.append(dot(b, b))
        mus.append(mu)
    return stars, norm, mus


def reduced_basis(columns):
    """Lenstra-Lenstra-Lovasz, delta=3/4. Track integral changes of basis."""
    B, T = list(columns), list(eye(len(columns)))
    i = 1
    while i < len(B):
        stars, norms, mu = _gram(B)
        for j in range(i-1, -1, -1):
            t = round(mu[i][j])
            if t:
                B[i], T[i] = plus(B[i], B[j], -t), plus(T[i], T[j], -t)
                stars, norms, mu = _gram(B)
        if norms[i] >= (F(3, 4)-mu[i][-1]**2)*norms[i-1]:
            i += 1
        else:
            B[i], B[i-1] = B[i-1], B[i]
            T[i], T[i-1] = T[i-1], T[i]
            i = max(i-1, 1)
    stars, norms, _ = _gram(B)
    return tuple(B), tuple(T), tuple(stars), tuple(norms)


def vertices(dim, cuts):
    """All vertices of a bounded polyhedron, including lower-dimensional ones."""
    out = set()
    for tight in combinations(cuts, dim):
        a, b = zip(*tight)
        inv = inverse(a)
        if inv is not None:
            candidate = matvec(inv, b)
            if candidate not in out and all(dot(v, candidate) <= k for v, k in cuts):
                out.add(candidate)
    return sorted(out)


def _barycentric(p, anchor, inverse_edges):
    x = matvec(inverse_edges, plus(p, anchor, -1))
    return (1-sum(x),)+x


def _simplex(points, d):
    """A simplex whose doubled barycentric bounds contain all the points."""
    anchor = points[0]
    base, extra = [anchor], []
    for pt in points[1:]:
        delta = plus(pt, anchor, -1)
        if len(rref(extra+[delta], d)[0]) > len(extra):
            extra.append(delta)
            base.append(pt)
        if len(extra) == d:
            break
    if len(extra) < d:
        return None
    while True:
        inv = inverse(transpose([plus(p, base[0], -1) for p in base[1:]]))
        for p in points:
            weights = _barycentric(p, base[0], inv)
            i = max(range(d+1), key=lambda j: abs(weights[j]))
            if abs(weights[i]) > 2:
                base[i] = p
                break
        else:
            return base, inv


def center_or_slices(simplex, points):
    """Find a central integer point or an integral normal of bounded width."""
    base, inv = simplex
    d = len(inv)
    c = tuple(sum(v)/F(d+1) for v in zip(*base))
    B, T, stars, norm = reduced_basis(transpose(inv))
    residual = matvec(inv, c)
    z = (0,)*d
    for b, u, w, t in reversed(list(zip(B, T, stars, norm))):
        k = round(dot(residual, w)/t)
        residual = plus(residual, b, -k)
        z = plus(z, u, k)
    if min(_barycentric(z, base[0], inv)) >= F(1, 2*(d+1)):
        return z, None
    normal = as_int(tuple(dot(v, stars[-1])/norm[-1] for v in transpose(inv)))
    values = [dot(normal, p) for p in points]
    return None, (normal, ceil(min(values)), floor(max(values)))


def _cut_under(a, b, base, cols):
    return tuple(dot(a, t) for t in cols), b-dot(a, base)


def _sections(cuts, oracle, normal, low, high, stats):
    g, U = unimodular(normal)
    coords = U[1:]
    for rhs in range(low + (-low) % g, high+1, g):
        base = times(rhs//g, U[0])
        def lift(x):
            return tuple(v+sum(a*t[j] for a, t in zip(x, coords))
                         for j, v in enumerate(base))
        def child(x):
            result = oracle(lift(x))
            return None if result is None else _cut_under(*result, base, coords)
        child_cuts = [_cut_under(a, b, base, coords) for a, b in cuts]
        stats["slices"] += 1
        z = solve(len(coords), child_cuts, child, stats)
        if z is not None:
            return lift(z)
    return None


def _line(cuts, oracle, stats):
    """An integer interval inside a bounded one-dimensional polyhedron."""
    lo = max(ceil(F(b, a[0])) for a, b in cuts if a[0] < 0)
    hi = min(floor(F(b, a[0])) for a, b in cuts if a[0] > 0)
    while lo <= hi:
        mid = (lo+hi)//2
        stats["queries"] += 1
        result = oracle((mid,))
        if result is None:
            return (mid,)
        (a,), b = result
        if a*mid <= b:
            raise ValueError("nonseparating cut")
        if a > 0:
            hi = min(hi, floor(F(b, a)))
        elif a < 0:
            lo = max(lo, ceil(F(b, a)))
        else:
            return None
    return None


def solve(d, initial, oracle, stats=None):
    """Integer point satisfying a bounded starting system and implicit cuts.

    Each row (a,b) means dot(a,x) <= b, with integer coefficients.
    oracle(x) returns None for success or a separating row valid at all
    solutions in this branch. The implementation never uses a floating LP.
    """
    if stats is None:
        stats = {}
    for k in ("queries", "cuts", "slices", "lower_dim"):
        stats.setdefault(k, 0)
    cuts = []
    for a, b in initial:
        if any(a):
            cuts.append((tuple(a), b))
        elif b < 0:
            return None
    if not d:
        stats["queries"] += 1
        result = oracle(())
        if result is not None and result[1] >= 0:
            raise ValueError("nonseparating cut")
        return () if result is None else None
    if d == 1:
        return _line(cuts, oracle, stats)
    while True:
        points = vertices(d, cuts)
        if not points:
            return None
        simplex = _simplex(points, d)
        if simplex is None:
            stats["lower_dim"] += 1
            a, b = next((a, b) for a, b in cuts if all(dot(a, p) == b for p in points))
            return _sections(cuts, oracle, a, b, b, stats)
        candidate, branch = center_or_slices(simplex, points)
        if branch is not None:
            return _sections(cuts, oracle, *branch, stats)
        stats["queries"] += 1
        row = oracle(candidate)
        if row is None:
            return candidate
        a, b = row
        if dot(a, candidate) <= b:
            raise ValueError("nonseparating cut")
        if not any(a):
            return None
        stats["cuts"] += 1
        cuts.append((a, b))


def parity_maps(origin, A, d):
    """Split the parameter lattice, not the parities of the selected counts."""
    doubled = tuple(times(2, row) for row in A)
    for p in product(range(2), repeat=d):
        yield image(origin, A, p), doubled
