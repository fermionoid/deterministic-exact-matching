"""Find a face retaining all surviving PMs and contained in every cover face.

See single_cover.md. The optimizer minimizes integer weights in the *input*
face and returns original edge ids. None means exclusion. A returned face can
still contain matchings with forbidden pairs; this is not a feasibility oracle.
"""
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import lcm


def _indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


@lru_cache(maxsize=16)
def _cuts(n, endpoints):
    # Omit singleton shores, which impose only degree equations.
    inc = [0]*n
    for i, (u, v) in enumerate(endpoints):
        inc[u] |= 1 << i
        inc[v] |= 1 << i
    cuts = []
    for size in range(3, n-2, 2):
        for extra in combinations(range(1, n), size-1):
            mask = inc[0]
            for u in extra:
                mask ^= inc[u]
            cuts.append(mask)
    return tuple(cuts)


def _small(n, endpoints, opt, forbidden, compatible):
    w = list(forbidden)
    minimum = 0
    for mask in _cuts(n, endpoints):
        if any(compatible[i] & mask for i in _indices(mask)):
            continue
        # No allowed pair can cross together. Every survivor crosses once.
        for i in _indices(mask):
            w[i] += 1
        minimum += 1
    M = opt(w)
    if M is None or sum(w[i] for i in M) != minimum:
        return None
    return tuple(w), minimum


def _kernel(rows, m):
    """Integer bases for the rational kernel, with no numeric tolerances."""
    a = [list(map(Fraction, row)) for row in rows]
    pivots = []
    for j in range(m):
        k = len(pivots)
        p = next((i for i in range(k, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[k], a[p] = a[p], a[k]
        div = a[k][j]
        a[k] = [v/div for v in a[k]]
        for i in range(len(a)):
            if i != k and a[i][j]:
                mul = a[i][j]
                a[i] = [u-mul*v for u, v in zip(a[i], a[k])]
        pivots.append(j)
    for j in range(m):
        if j in pivots:
            continue
        b = [Fraction(int(i == j)) for i in range(m)]
        for row, k in zip(a, pivots):
            b[k] = -row[j]
        scale = lcm(*(x.denominator for x in b))
        yield [int(x*scale) for x in b]


def _heavy(counts, m):
    """Compress a positive combination without changing its mean."""
    D = m+1
    mass = dict(counts)
    while len(mass) > D:
        keys = list(mass)[:D+1]
        rows = [[1]*(D+1)]+[[int(e in M) for M in keys] for e in range(m)]
        c = next(_kernel(rows, D+1))
        theta = min(Fraction(mass[M], a) for M, a in zip(keys, c) if a > 0)
        for M, a in zip(keys, c):
            mass[M] -= theta*a
            if not mass[M]:
                del mass[M]
    return max(mass, key=mass.get)


def _inverse_square(R):
    """Positive multiple of R^-2, by integer fraction-free elimination."""
    d = len(R)
    rows = [row+[int(i == j) for j in range(d)] for i, row in enumerate(R)]
    prev = 1
    for k in range(d):
        pivot = rows[k][k]
        assert pivot > 0
        for i in range(d):
            if i != k:
                c = rows[i][k]
                rows[i] = [(a*pivot-b*c)//prev for a, b in zip(rows[i], rows[k])]
        prev = pivot
    adj = [row[d:] for row in rows]
    return [[sum(x*y for x, y in zip(a, b)) for b in adj] for a in adj]


def _sample(opt, blocked, compatible, J):
    """One test of single_cover §2 using the rational inverse update of §6."""
    m = len(blocked)
    D = m+1
    # A surviving completion of J never uses a forbidden neighbor of J.
    penalty = [int(blocked[i] or any(i != j and not (compatible[i] >> j & 1)
                                   for j in J))-int(i in J) for i in range(m)]

    def maximize(w):
        scale = 1+sum(map(abs, w))
        M = opt([scale*a-b for a, b in zip(penalty, w)])
        if M is None or sum(penalty[i] for i in M) != -len(J):
            return None
        return tuple(sorted(M))

    def triangle(M):
        # Violation of an unknown common tight odd cut requires three edges
        # of M which are pairwise incompatible.
        for i, j, k in combinations(M, 3):
            if not ((compatible[i] >> j & 1) or (compatible[i] >> k & 1)
                    or (compatible[j] >> k & 1)):
                return (1 << i) | (1 << j) | (1 << k)
        return 0

    # Cheap valid inequalities before the general update. Every survivor
    # uses at most one edge per incompatibility clique.
    tried = set()
    w = [0]*m
    for _ in range(m+1):
        M = maximize(w)
        if M is None or -sum(w[i] for i in M) > len(tried):
            return None
        clique = triangle(M)
        if not clique:
            return M
        for i, bits in enumerate(compatible):
            if not blocked[i] and not bits & clique:
                clique |= 1 << i
        if clique in tried:
            break
        tried.add(clique)
        for i in _indices(clique):
            w[i] -= 1

    # Use a fixed integer denominator a, R/a = alpha*I + sum(A + I/a).
    a = 2*D*D
    alpha = 2*a*D*(D+1)**2
    R = [[a*alpha*int(i == j) for j in range(D)] for i in range(D)]
    free = [(i+1, j+1) for i, bits in enumerate(compatible)
            for j in _indices(bits) if j > i]
    counts = Counter()
    for _ in range(alpha*a):
        C = _inverse_square(R)
        w = [2*C[0][i]+C[i][i] for i in range(1, D)]
        M = maximize(w)
        if M is None or not triangle(M):
            return M
        positive = [(i, j) for i, j in free if C[i][j] > 0]
        best = C[0][0]+sum(w[i] for i in M)+2*sum(C[i][j] for i, j in positive)
        if best < 0:
            return None
        counts[M] += 1
        for i in range(D):
            R[i][i] += 1
        R[0][0] += a
        for e in M:
            i = e+1
            R[0][i] += a
            R[i][0] += a
            R[i][i] += a
        for i, j in positive:
            R[i][j] += a
            R[j][i] += a
    return _heavy(counts, m)


def _separate(n, endpoints, M0, caps, threshold):
    """An odd cut below threshold crossing M0 exactly once, or None.

    Contract all but one matched pair. A shortest augmenting path max flow
    on integral capacities suffices, even with large weights and parallels.
    """
    for e in M0:
        s, t = endpoints[e]
        rep = list(range(n))
        for f in M0:
            if f != e:
                u, v = endpoints[f]
                rep[v] = u
        residual = [Counter() for _ in range(n)]
        for (u, v), c in zip(endpoints, caps):
            x, y = rep[u], rep[v]
            if c and x != y:
                residual[x][y] += c
                residual[y][x] += c
        flow = 0
        while flow < threshold:
            prev = {s: None}
            todo = deque([s])
            while todo and t not in prev:
                u = todo.popleft()
                for v, cap in residual[u].items():
                    if cap > 0 and v not in prev:
                        prev[v] = u
                        todo.append(v)
            if t not in prev:
                return [int((rep[u] in prev) != (rep[v] in prev)) for u, v in endpoints]
            amount = threshold-flow
            v = t
            while v != s:
                u = prev[v]
                amount = min(amount, residual[u][v])
                v = u
            v = t
            while v != s:
                u = prev[v]
                residual[u][v] -= amount
                residual[v][u] += amount
                v = u
            flow += amount
    return None


def _expose(n, endpoints, samples):
    """Compute one integer exposing weight for the smallest face of samples."""
    m = len(endpoints)
    h = len(samples)
    count = Counter(i for M in samples for i in M)
    weights = [int(i not in count) for i in range(m)]
    equations = [[int(v in edge) for edge in endpoints] for v in range(n)]
    equations += [[int(i == j) for i in range(m)] for j in range(m) if not count[j]]
    minimum = 0
    while True:
        cut = None
        for b in _kernel(equations, m):
            scale = (m+1)*(1+max(map(abs, b)))
            for sign in (1, -1):
                caps = [count[i]*scale+sign*b[i] for i in range(m)]
                cut = _separate(n, endpoints, samples[0], caps, h*scale)
                if cut is not None:
                    break
            if cut is not None:
                break
        if cut is None:
            return tuple(weights), minimum
        equations.append(cut)
        weights = [a+b for a, b in zip(weights, cut)]
        minimum += 1


def _large(n, endpoints, opt, forbidden, compatible):
    samples = []
    covered = set()
    m = len(endpoints)

    def record(J):
        if J in covered:
            return True
        M = _sample(opt, forbidden, compatible, J)
        if M is None:
            return False
        samples.append(M)
        covered.update((i,) for i in M)
        covered.update(combinations(M, 2))
        return True

    if not record(()):
        return None
    for i in range(m):
        if not forbidden[i]:
            record((i,))
    for i, mask in enumerate(compatible):
        for j in _indices(mask):
            if i < j:
                record((i, j))
    return _expose(n, endpoints, samples)


def shrink(n, edges, opt, dead1, dead2):
    """Return None or (weights, minimum) on the face optimized by opt.

    Edge ids index the loopless triples (u, v, w) of edges. dead1 contains
    forbidden ids and dead2 contains forbidden unordered pairs of distinct
    ids. Edges sharing an endpoint cannot co-occur. The caller may also
    forbid pairs that cannot occur in the given face, before invoking shrink.
    """
    endpoints = tuple((u, v) for u, v, _ in edges)
    m = len(endpoints)
    if n < 0 or n % 2 or any(not (0 <= u < n and 0 <= v < n and u != v)
                            for u, v in endpoints):
        raise ValueError("expected an even loopless graph on vertices 0..n-1")
    dead = set(dead1)
    forbidden = [int(i in dead) for i in range(m)]
    live = sum(1 << i for i in range(m) if i not in dead)
    incident = [0]*n
    for i, (u, v) in enumerate(endpoints):
        incident[u] |= 1 << i
        incident[v] |= 1 << i
    compatible = [live & ~(incident[u] | incident[v]) if i not in dead else 0
                  for i, (u, v) in enumerate(endpoints)]
    has_conflict = False
    for i, j in dead2:
        if compatible[i] >> j & 1:
            compatible[i] ^= 1 << j
            compatible[j] ^= 1 << i
            has_conflict = True
    if not has_conflict:
        M = opt(forbidden)
        if M is None or any(forbidden[i] for i in M):
            return None
        return tuple(forbidden), 0
    method = _small if n <= 14 else _large
    return method(n, endpoints, opt, forbidden, compatible)
