"""Independent checks of the character and weighting formulas.

Only integer and rational arithmetic. No representation theory software.
The asymptotic theorem is a proof in the note, not a numerical inference.
"""
from collections import Counter
from fractions import Fraction
from math import factorial

from birkhoff import (arms, ballot, character, diagrams, finite_weights, first_row,
                      frobenius, limit_contribution, remove, run_counts, tableaux,
                      test_by_runs, transpose, weight)


def rim_data(lam):
    """Independently list removable ribbons as connected skew diagrams.

    A ribbon beginning in row i and ending in j leaves row k with
    lam[k+1]-1 boxes for i <= k < j. Try every length of the final row.
    Also check connectivity, absence of squares and the actual sign.
    """
    whole = {(i, j) for i, a in enumerate(lam) for j in range(a)}
    for i in range(len(lam)):
        for j in range(i, len(lam)):
            for end in range(lam[j+1] if j+1 < len(lam) else 0, lam[j]):
                tau = tuple(v for v in (lam[:i]+tuple(x-1 for x in lam[i+1:j+1])
                                        +(end,)+lam[j+1:]) if v)
                rest = whole-{(p, q) for p, row in enumerate(tau) for q in range(row)}
                seen = {min(rest)}
                todo = list(seen)
                for r, s in todo:
                    assert not {(r+1, s), (r+1, s+1), (r, s+1)} <= rest
                    for z in ((r+1, s), (r-1, s), (r, s-1), (r, s+1)):
                        if z in rest and z not in seen:
                            todo.append(z)
                            seen.add(z)
                assert rest == seen
                yield len(rest), i, j, (-1)**(j-i), tau


def arm_ratio(a, b, i, c):
    t = Fraction(factorial(a[i]), factorial(a[i]-c))
    for j, other in enumerate(a):
        if j != i:
            t *= Fraction(abs(a[i]-c-other), abs(a[i]-other))
    for y in b:
        t *= Fraction(a[i]+y+1, a[i]-c+y+1)
    return t


def ratio(lam, i, j, c, stats):
    a, b = arms(lam), arms(transpose(lam))
    n = sum(lam)
    if i < len(a) and a[i] >= c:
        x = arm_ratio(a, b, i, c)
        stats["arm"] += 1
    elif i >= len(a):
        # Identify the transposed row by the changing leg coordinate.
        tau = remove(lam, c, i)[1]
        changed, = set(b)-set(arms(transpose(tau)))
        x = arm_ratio(b, a, b.index(changed), c)
        stats["leg"] += 1
    else:
        x = a[i]
        y = c-x-1
        assert y in b
        value = c*factorial(x)*factorial(y)
        for u in a:
            if u != x:
                value *= Fraction(u+y+1, abs(u-x))
        for v in b:
            if v != y:
                value *= Fraction(v+x+1, abs(v-y))
        x = value
        stats["both"] += 1
    return Fraction(x*factorial(n-c), factorial(n))


def run(limit=21):
    stats = Counter()
    for n in range(1, limit+1):
        dimensions = 0
        orthog = Counter()
        sizes = Counter()
        beta, q = finite_weights(n, n)
        for lam in diagrams(n):
            stats["shapes"] += 1
            f = frobenius(lam)
            assert f == tableaux(lam)
            dimensions += f*f
            mu = lam[1:]
            assert limit_contribution(mu) >= 0
            p = run_counts(mu)
            assert sum(p) == tableaux(mu)
            assert all(a >= b for a, b in zip(p[1:-2], p[2:-1]))
            by_size = Counter()
            first = Counter()
            for c, i, j, sign, tau in rim_data(lam):
                stats["ribbons"] += 1
                assert remove(lam, c, i) == (sign, tau)
                assert ratio(lam, i, j, c, stats) == Fraction(tableaux(tau), f)
                by_size[c] += sign*tableaux(tau)
                if i == 0:
                    first[c] += sign*tableaux(tau)
            for c in range(1, n+1):
                actual = character(lam, c)
                assert actual == by_size[c]
                assert first_row(lam, c) == first[c]
                assert actual == (-1)**(c-1)*character(transpose(lam), c)
                orthog[c] += actual**2
                sizes[c] += f*actual
                stats["characters"] += 1
            top = sum(t*first[n-l] for l, t in beta.items())
            assert test_by_runs(mu, q) == top
            for m in range(n):
                assert ballot(lam, m) <= tableaux(lam, (n-m,))
        assert dimensions == factorial(n)
        for c in range(1, n+1):
            assert orthog[c] == (c*factorial(n-c) if c > 1 else factorial(n))
            assert sizes[c] == (0 if c > 1 else factorial(n))
    assert weight(0) == Fraction(8, 9)
    for j in range(500):
        assert weight(j)+1 < weight(j+1)
    print("Verified by shape", dict(stats))
    print("All three ribbon types, first row, folding, initial runs, ballot bounds and orthogonality OK")
    return stats


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    run()
