"""An alternative character calculation by multiplication of series.

Checks all cycle lengths, including the extremes, in the indicated finite
range. No floating point arithmetic and no representation theory package.
"""
from fractions import Fraction
from math import prod
from random import Random

from birkhoff import arms, diagrams, frobenius, remove, transpose


def times(x, a):
    """Multiply by (1-a*t) modulo t^len(x)."""
    for i in range(len(x)-1, 0, -1):
        x[i] -= a*x[i-1]


def divide(x, a):
    for i in range(1, len(x)):
        x[i] += a*x[i-1]


def normalized(lam, c):
    """Evaluate (n)_c chi^lambda(c)/f^lambda via the coefficient at infinity."""
    v = [1]+[0]*(c+1)
    for j in range(c):
        times(v, j)
    for a, b in zip(arms(lam), arms(transpose(lam))):
        times(v, a+c)
        times(v, -b-1)
        divide(v, a)
        divide(v, c-b-1)
    assert not v[c+1] % c
    return -v[c+1]//c


def leading(lam, c):
    return sum(i**c for i in arms(lam))-sum((-1-j)**c for j in arms(transpose(lam)))


def check_small(limit=18):
    total = 0
    for n in range(1, limit+1):
        for lam in diagrams(n):
            f = frobenius(lam)
            for c in range(1, n+1):
                value = normalized(lam, c)
                signed = 0
                for i in range(len(lam)):
                    sg, tau = remove(lam, c, i)
                    if sg:
                        signed += sg*frobenius(tau)
                assert f*value == signed*prod(range(n-c+1, n+1))
                total += 1
    return total


def test_shapes(n):
    """Extremes, near rectangles and shapes with many small rows."""
    rng = Random(n)
    z = int(n**.5)
    for s in (0, 1, z, n//8, n//4, n//2):
        a, b = n-s, s
        yield tuple(x for x in (a, b) if x)
        yield (a,)+(1,)*b
        if b:
            yield (a,)+(2,)*(b//2)+(1,)*(b % 2)
    for b in (3, 4, 5, z):
        yield tuple([n//b+1]*(n % b)+[n//b]*(b-n % b))
    for _ in range(6):
        parts, left = [], n
        while left:
            x = rng.randint(1, left)
            parts.append(x)
            left -= x
        yield tuple(sorted(parts, reverse=True))


def large():
    # The constant 4000 below is deliberately conservative. This checks
    # short-cycle estimates where c^2/n is small, not an asymptotic proof.
    count = 0
    worst = Fraction()
    for n in (2048, 4096, 8192, 16384):
        for shape in test_shapes(n):
            for lam in (shape, transpose(shape)):
                m = max(n//4, len(lam), lam[0])
                for c in range(2, int(n**.5/10)+1):
                    error = abs(normalized(lam, c)-leading(lam, c))
                    ratio = Fraction(n*error, c*c*m**c)
                    worst = max(worst, ratio)
                    assert ratio <= 4000, (lam, c, ratio)
                    count += 1
    print("Short-cycle samples", count, "maximum error multiplier", str(worst))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    print("Series and ribbons agree", check_small())
    large()
