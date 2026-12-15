"""Obstructions to joint projection tests, with exact rational checks.

A period p and capacity u contribute p times a count in {0,...,u}.
The red/blue graph realizing the box is built by rings(). The large examples
are checked in compressed form. Expanding them can take exponential space.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from random import Random
from integer_sections import rref, dot, transpose, plus, times, as_int


def rings(period, capacity, shuffle=None):
    """Build a simple connected bipartite graph with common hub."""
    if not period or len(period) != len(capacity) or min(period) < 2 or min(capacity) < 1:
        raise ValueError("need equal nonempty lists with periods >=2 and widths >=1")
    n = dot(period, capacity)
    hub = range(sum(capacity))
    groups = [hub]
    arcs = []
    first = len(hub)
    for p, u in zip(period, capacity, strict=True):
        nodes = [range(first + i * u, first + (i + 1) * u) for i in range(p - 1)]
        first += (p - 1) * u
        groups.extend(nodes)
        arcs.extend(zip([hub] + nodes, nodes + [hub]))
    assert first == n
    E = [(x, y + n, 0) for A in groups for x in A for y in A]
    E.extend((x, y + n, 1) for A, B in arcs for x in A for y in B)
    if shuffle is not None:
        r = Random(shuffle)
        order = r.sample(range(2 * n), 2 * n)
        E = [(order[x], order[y], c) for x, y, c in E]
        r.shuffle(E)
    return dict(n=2 * n, edges=E, r=n // 2)


@dataclass(frozen=True)
class Obstruction:
    periods: tuple
    sizes: tuple
    directions: tuple
    h: int
    d: int

    @property
    def free(self):
        return tuple(u - 2 * self.h for u in self.sizes)

    def check(self):
        """Sufficient conditions for all simultaneous projection tests to pass.

        Absence of the actual midpoint requires a separate argument.
        """
        assert self.h >= 0 and self.d >= 1 and self.directions
        assert min(self.periods) >= 2 and len(self.sizes) == len(self.periods)
        assert all(dot(self.periods, g) == 0 for g in self.directions)
        for width, row in zip(self.free, transpose(self.directions), strict=True):
            assert (width + sum(row)) % 2 == 0
            assert width > 2 * self.d
            for a in range(self.d + 1):
                assert sum(sorted(map(abs, row), reverse=True)[: self.d - a]) <= width - 2 * a


def three(h=0):
    """One arbitrary auxiliary count and h arbitrary edge decisions."""
    if h < 0:
        raise ValueError(h)
    L = 2 * h + 3
    p = (2 * L, 2 * L + 2, L * (2 * L + 1))
    A = (L + 2 + 2 * h, L + 1 + 2 * h, 4 + 2 * h)
    return Obstruction(p, A, ((L, L, -2), (L + 1, -L, 0)), h, 1)


def hadamard(d, h):
    """A symbolic box for d auxiliary counts and h edge decisions."""
    if h < 0 or d < 1:
        raise ValueError("positive d, nonnegative h required")
    m = 1 << ((d + 1) ** 2 - 1).bit_length()
    H = tuple(tuple((-1) ** ((i & j).bit_count()) for j in range(m)) for i in range(m))
    scale = 2 * h + 2 * d + 2
    A = scale + 1
    B = (d + 1) * scale - 2
    radix = 1 + B + scale * m * A
    digits = tuple(radix**i for i in range(m))
    raw = tuple(-scale * dot(col, digits) for col in transpose(H)) + digits
    # Reflect every component with negative coefficient around its midpoint.
    dirs = []
    for j in range(m):
        v = tuple(int(i == j) for i in range(m)) + times(scale, tuple(row[j] for row in H))
        dirs.append(tuple(x if a > 0 else -x for x, a in zip(v, raw, strict=True)))
    return Obstruction(tuple(2 * abs(x) for x in raw), (A,) * m + (B,) * m, tuple(dirs), h, d)


def coordinates(columns, target):
    """Basic solution over Q with nonpivots zero. None if outside the span."""
    k = len(columns)
    if not k:
        return None if any(target) else ()
    A, piv = rref(transpose(tuple(columns) + (tuple(target),)), k + 1)
    if k in piv:
        return None
    out = [F(0)] * k
    for i, j in enumerate(piv):
        out[j] = A[i][-1]
    return tuple(out)


def certificate(box, labels):
    """Produce two points with equal projections, one fractional, one integral.

    labels[i][j] is the integer d-vector paid when free copy j of ring i
    switches from blue to red. Fixed contribution and blue baseline cancel.
    The integral point may have coordinates outside [0,1].
    """
    box.check()
    r = box.d
    assert tuple(map(len, labels)) == box.free
    assert all(
        len(tag) == r and all(type(k) is int for k in tag) for block in labels for tag in block
    )
    pool = [list(range(u)) for u in box.free]
    pairs = []
    chosen = []
    for i, block in enumerate(labels):
        while len(chosen) < r:
            first = pool[i][0]
            for j in pool[i][1:]:
                diff = plus(block[j], block[first], -1)
                if coordinates(chosen, diff) is None:
                    chosen.append(diff)
                    pairs.append((i, first, j))
                    pool[i].remove(first)
                    pool[i].remove(j)
                    break
            else:
                break
    # Residual tags in the same block all agree in the quotient by chosen.
    representative = [a[js[0]] for a, js in zip(labels, pool, strict=True)]
    W = transpose(representative)
    dirs = box.directions
    images = tuple(tuple(dot(row, g) for row in W) for g in dirs)
    target = tuple(F(sum(x), 2) for x in transpose(images))
    coeff = coordinates(tuple(chosen) + images, target)
    assert coeff is not None
    x = coeff[len(chosen) :]
    nearest = tuple(round(a) for a in x)
    formal = tuple(F(1, 2) - k for k in nearest)
    real = plus(x, nearest, -1)
    assert sum(a != 0 for a in real) <= r - len(chosen)

    def lift(u):
        return tuple(
            F(len(js), 2) + dot(row, u) for js, row in zip(pool, transpose(dirs), strict=True)
        )

    whole = as_int(lift(formal))
    part = lift(real)
    # Integral affine combinations of the zero vector and the unit vectors
    # give every integer vector, including ones beyond the available widths.
    a = [[0] * n for n in box.free]
    b = [[F(0)] * n for n in box.free]
    for i, idx in enumerate(pool):
        a[i][idx[0]] = whole[i]
        for j in idx:
            b[i][j] = part[i] / len(idx)

    def value(z):
        return tuple(
            sum(
                t[i] * w
                for block, row in zip(labels, z, strict=True)
                for t, w in zip(block, row, strict=True)
            )
            for i in range(r)
        )

    # The remaining error is in the span of differences on disjoint pairs.
    # Match its fractional parts by moving along those pairs.
    correction = coordinates(chosen, plus(value(a), value(b), -1))
    assert correction is not None
    for (i, j, k), c in zip(pairs, correction, strict=True):
        shift = -(c.numerator // c.denominator)
        a[i][j] = 1 - shift
        a[i][k] = shift
        b[i][j] = 1 - c - shift
        b[i][k] = c + shift
    assert all(type(x) is int for row in a for x in row)
    assert all(0 <= x <= 1 for row in b for x in row)
    for z in (a, b):
        assert 2 * dot(box.periods, tuple(map(sum, z))) == dot(box.periods, box.free)
    assert value(a) == value(b)
    return a, b
