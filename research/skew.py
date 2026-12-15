"""Skew corners and exact matching extensions. Research draft, see skew.md.

A construction in two forms. 'weighted' uses diagonal pairs with parallel
edges. 'unit' gives a simple subcubic red-blue cactus with O(horizon^2)
edges. The optional vertices can be closed into an ordinary matching test.
No third-party modules.
"""
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Instance:
    n: int
    options: tuple[tuple[int, int], ...]
    edges: tuple[tuple[int, int, int], ...]
    d: int

    def closed(self):
        """Return (part size, edge list) for ordinary exact matching."""
        m = len(self.options)
        if not m:
            raise ValueError("at least one option is required")
        n, E = self.n, list(self.edges)
        for i in range(m-1):
            k = n+m+i
            for j in (n+i, n+i+1):
                E.extend(((j, k, 0), (k, j, 0)))
        return n+2*m-1, tuple(E)


def _index(size, points):
    if not isinstance(size, int) or size < 1:
        raise ValueError("positive grid size required")
    points = sorted(set(tuple(t) for t in points))
    rows = {}
    for i, (x, p) in enumerate(points):
        if not all(isinstance(a, int) and 0 <= a < size for a in (x, p)):
            raise ValueError("point outside the grid")
        rows.setdefault(x, []).append((i, p))
    return tuple(points), rows


def corner(size, points):
    """Return (x, p, h, q) for (x,p), (x,p+h), (x+h,q), or None."""
    _, data = _index(size, points)
    for x, row in data.items():
        for (_, p), (_, v) in product(row, repeat=2):
            h = v-p
            if h and x+h in data:
                return x, p, h, data[x+h][0][1]
    return None


def weighted(size, points):
    pts, data = _index(size, points)
    n, d = len(data), 4*size
    edges = []
    for i, (x, row) in enumerate(data.items()):
        s = size+x
        edges.extend(((i, i, 0), (i, i, d-s)))
        for j, p in row:
            edges.extend(((n+j, i, p), (i, n+j, s-p)))
    return Instance(n, pts, tuple(edges), d)


def unit(size, points, *, connected=True):
    """The expanded red-blue instance with optional rows/columns last."""
    pts, data = _index(size, points)
    d, n = 4*size, 0
    arcs, enter, leave = [], {}, {}
    old = None

    def fresh():
        nonlocal n
        n += 1
        return n-1

    def chain(vertices):
        arcs.extend((a, b, 1) for a, b in zip(vertices, vertices[1:]))

    for x, row in data.items():
        s = size+x
        c = fresh()
        left = [fresh() for _ in range(1+max(p for _, p in row))]
        right = [c]+[fresh() for _ in range(max(s-p for _, p in row))]
        chain(left[::-1])
        arcs.append((left[0], c, 0))
        chain(right)
        chain([c]+[fresh() for _ in range(d-s-1)]+[c])
        if connected and old is not None:
            chain([old]+[fresh() for _ in range(d)]+[left[-1]])
        old = right[-1]
        for j, p in row:
            enter[j], leave[j] = left[p], right[s-p]
    E = [(i, i, 0) for i in range(n)]+arcs
    for j in range(len(pts)):
        E.extend(((n+j, enter[j], 0), (leave[j], n+j, 0)))
    return Instance(n, pts, tuple(E), d)


def sphere(width, dimension):
    """A sphere and a largest orthogonal fiber in each retained row.

    The geometric idea is due to Beker (arXiv:2402.19169, Section 2).
    Runtime grows exponentially in the dimension. Use small parameters.
    """
    if not all(isinstance(q, int) and q > 0 for q in (width, dimension)):
        raise ValueError("positive integer width and dimension required")
    box = tuple(product(range(width), repeat=dimension))
    base = 2*width

    def code(v):
        return sum(x*base**j for j, x in enumerate(v))

    def largest(key):
        bins = {}
        for v in box:
            bins.setdefault(key(v), []).append(v)
        return max(bins.values(), key=len)

    points = []
    for x in largest(lambda u: sum(z*z for z in u)):
        for p in largest(lambda v: sum(a*b for a, b in zip(x, v))):
            points.append((code(x), code(p)))
    return base**dimension, tuple(points)


def power(size, points, exponent):
    """Cartesian digit powers of a set without skew corners modulo size."""
    pts, data = _index(size, points)
    if not isinstance(exponent, int) or exponent < 1:
        raise ValueError("positive exponent required")
    for x, row in data.items():
        for (_, u), (_, v) in product(row, repeat=2):
            if u != v and (x+v-u) % size in data:
                raise ValueError("seed contains a modular skew corner")
    res = [(0, 0)]
    for _ in range(exponent):
        res = [(size*a+x, size*b+y) for a, b in res for x, y in pts]
    return size**exponent, tuple(res)


if __name__ == "__main__":
    for pts in (((0, 0), (0, 2), (1, 0), (1, 2)),
                ((0, 0), (0, 2), (2, 0), (2, 2))):
        g = unit(3, pts)
        print("points", pts, "skew corner", corner(3, pts))
        print("target", g.d, "mandatory", g.n, "closed part size", g.closed()[0])
