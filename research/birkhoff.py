"""Exact finite calculations for birkhoff.md. Standard library only.

Partitions are tuples of positive row lengths. A standard tableau count
of an invalid skew shape is zero. Indices for rows and rim starts in the
Python code are zero based. The note uses one based diagram coordinates.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod


def diagrams(n, cap=None):
    if n == 0:
        yield ()
        return
    for a in range(min(n, n if cap is None else cap), 0, -1):
        for rest in diagrams(n-a, a):
            yield (a, *rest)


def transpose(lam):
    if not lam:
        return ()
    rows = len(lam)
    out = []
    for j in range(lam[0]):
        while lam[rows-1] <= j:
            rows -= 1
        out.append(rows)
    return tuple(out)


@lru_cache(None)
def tableaux(lam, inner=()):
    """Remove a possible location of the last entry."""
    if len(inner) > len(lam) or any(x < y for x, y in zip(lam, inner)):
        return 0
    if lam == inner:
        return 1
    ans = 0
    for i, a in enumerate(lam):
        if i+1 < len(lam) and lam[i+1] == a or i < len(inner) and inner[i] == a:
            continue
        new = lam[:i]+(a-1,)+lam[i+1:]
        ans += tableaux(new if new[-1] else new[:-1], inner)
    return ans


def arms(lam):
    return tuple(x-i-1 for i, x in enumerate(lam) if x > i)


def frobenius(lam):
    a, b = arms(lam), arms(transpose(lam))
    num = factorial(sum(lam))
    for t in (a, b):
        num *= prod(x-y for x, y in combinations(t, 2))
    den = prod(factorial(x) for x in a+b)*prod(x+y+1 for x in a for y in b)
    if num % den:
        raise AssertionError("nonintegral dimension")
    return num//den


def remove(lam, c, row):
    """One beta-number move. Return (sign, shape), or (0, ())."""
    if c <= 0 or not 0 <= row < len(lam):
        raise ValueError("invalid move")
    n = len(lam)
    beads = [x+n-1-i for i, x in enumerate(lam)]
    dst = beads[row]-c
    if dst < 0 or dst in beads:
        return 0, ()
    sign = (-1)**sum(dst < j < beads[row] for j in beads)
    beads[row] = dst
    path = sorted(beads, reverse=True)
    return sign, tuple(a+i+1-n for i, a in enumerate(path) if a+i+1 > n)


def term(lam, c, row):
    sign, rest = remove(lam, c, row)
    return sign*tableaux(rest)


def character(lam, c):
    return sum(term(lam, c, i) for i in range(len(lam)))


def first_row(lam, c):
    """Jacobi-Trudi expansion along the differentiated first row."""
    ell = sum(lam)-c
    mu = lam[1:]
    r = sum(mu)
    return sum((-1)**i*comb(ell, r-i)*tableaux(mu, (1,)*i)
               for i in range(len(mu)+1))


def weight(j):
    """Infinite even test, coefficient of z^j."""
    if j < 0:
        return Fraction()
    return 2*j+1+Fraction((-1)**j*(2*j-1), 3**(j+2))


def limit_contribution(mu):
    return sum((-1)**i*weight(sum(mu)-i)*tableaux(mu, (1,)*i)
               for i in range(len(mu)+1))


def finite_weights(n, high):
    """R(z)=(1+z)Q(z) with an exclusive cutoff for fixed points."""
    if not 0 < high <= n:
        raise ValueError("bad window")
    q = [Fraction() for _ in range(n+1)]
    beta = {}
    for ell in range(2, high, 2):
        beta[ell] = Fraction(ell, 2**ell)
        for j in range(ell):
            q[j] += beta[ell]*comb(ell-1, j)
    return beta, q


def run_counts(mu):
    k = len(mu)
    cumulative = [tableaux(mu, (1,)*h) for h in range(k+2)]
    return [a-b for a, b in zip(cumulative, cumulative[1:])]


def test_by_runs(mu, q):
    """First row of a weighted test after summation by initial vertical run."""
    r = sum(mu)
    return sum(v*(q[r]+((-1)**h*q[r-h-1] if h < r else 0))
               for h, v in enumerate(run_counts(mu)))


def ballot(lam, m):
    """Count interleavings keeping the top row at least as long as the rest."""
    n, r = sum(lam), sum(lam[1:])
    if not r <= m <= n or 2*r > n:
        return 0
    q = r-(n-m)-1
    return (comb(m, r)-(comb(m, q) if q >= 0 else 0))*tableaux(lam[1:])


def one_cycle(p, q):
    """Rows in the single nontrivial cycle, or empty otherwise."""
    inv = {v: i for i, v in enumerate(p)}
    diff = {i for i in range(len(p)) if p[i] != q[i]}
    if not diff:
        return ()
    order, i = [], min(diff)
    while i in diff:
        order.append(i)
        diff.remove(i)
        i = inv[q[i]]
    return () if diff else tuple(order)


def balanced_cycle(table, allowed=None):
    """Find two bijections with equal sums and one even exchange.

    Entries can be scalar integers or tuples of integers. Small cases
    only. Enumeration is not a polynomial-time search algorithm.
    """
    from itertools import permutations

    n = len(table)
    if not n or any(len(row) != n for row in table):
        raise ValueError("nonempty square table required")
    grid = [[(x,) if isinstance(x, int) else tuple(x) for x in row] for row in table]
    dims = len(grid[0][0])
    if any(len(u) != dims for row in grid for u in row):
        raise ValueError("inconsistent tuple lengths")
    buckets = {}
    for q in permutations(range(n)):
        k = tuple(sum(grid[i][q[i]][j] for i in range(n)) for j in range(dims))
        for p in buckets.get(k, ()):
            cycle = one_cycle(p, q)
            if cycle and len(cycle) % 2 == 0 and (allowed is None or len(cycle) in allowed):
                return p, q, cycle
        buckets.setdefault(k, []).append(q)
    return None


def cancel_board(p, q, n, target, *, full=False):
    """Matrix of edge colors. Use a balanced cycle on k majority-color rows."""
    k, small = len(p), min(target, n-target)
    c = one_cycle(p, q)
    if (not c or len(c) % 2 or k != n-small or len(q) != k or
            set(p) != set(range(k)) or set(q) != set(range(k))):
        raise ValueError("need a single even exchange on the majority block")
    majority, minority = ("B", "R") if target == small else ("R", "B")
    return tuple("".join(majority if i < k and j in (p[i], q[i])
                         else minority if full or i < k or j < k or i == j else "."
                         for j in range(n)) for i in range(n))
