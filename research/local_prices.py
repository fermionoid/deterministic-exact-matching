"""Opposite endpoint disagreements in a family of simple red/blue graphs.

All tests in this file are finite checks for the proof in agreement.md.
"""

from collections import Counter
from math import comb
from random import Random


class Routes:
    """One extra row per path forces one exit, with cost equal to its position."""

    def __init__(self, m, b):
        if m < 2 or b < 1:
            raise ValueError("need m >= 2 and b >= 1")
        self.m, self.b = m, b
        r = b + 2
        span = 2 * r + 1
        self.span = span
        self.r = r
        n = m * (span + 2)
        self.n = n
        L, R = 2 * n - 2, 2 * n - 1
        self.hub = (L, R)
        self.parts = []
        E = []
        for i in range(m):
            start = i * span
            U = list(range(start, start + r))
            W = list(range(start + r, start + 2 * r - 1))
            helpers = [start + 2 * r - 1, start + 2 * r]
            X = list(range(n + start, n + start + r - 1))
            Y = list(range(n + start + r - 1, n + start + 2 * r - 1))
            p, q = n + start + 2 * r - 1, n + start + 2 * r
            self.parts.append((U, W, helpers, X, Y, p, q))
            for rows, cols in ((U, X + [p, q]), (W, Y), (helpers, X + Y + [p, q, L, R])):
                E.extend((a, c, 0) for a in rows for c in cols)
        self.paths = []
        for side in (0, 1):
            first = m * span + side * m
            row = list(range(first, first + m))
            internal = list(range(n + first - side, n + first - side + m - 1))
            exits = [self.parts[i if side == 0 else m - 1 - i][5 + side] for i in range(m)]
            self.paths.append((row, internal, exits))
            for j, v in enumerate(row):
                E.append((v, exits[j], 0))
                if j:
                    E.append((v, internal[j - 1], 0))
                if j + 1 < m:
                    E.append((v, internal[j], 1))
        self.edges = tuple(E)
        self.pos = {(a, c): j for j, (a, c, w) in enumerate(E)}
        assert len(self.pos) == len(E)

    def input(self):
        return dict(n=2 * self.n, r=self.m - 1, edges=self.edges)

    def pivots(self, blocks):
        """Separate the four possible conflicting pairs from the named blocks."""
        assert len(blocks) == 2 * self.n and max(Counter(blocks).values()) <= self.b

        def other(pool, u):
            return next(v for v in pool if blocks[u] != blocks[v])

        choices = []
        for U, W, helpers, X, Y, p, q in self.parts:
            x, w = X[0], W[0]
            u, z = other(U, x), other(Y, w)
            choices.append((u, x, w, z, other(U, u), other(Y, z), other(X, x), other(W, w)))
        return choices

    def choose(self, i, j, signs, pivots):
        """Edge chosen at each vertex. Exit P_i and Q_j, zero-based."""
        out = [None] * (2 * self.n)

        def point(v, k):
            assert out[v] is None and v in self.edges[k][:2]
            out[v] = k

        def pair(a, c):
            h = self.pos[a, c]
            point(a, h)
            point(c, h)

        for (rows, internal, exits), target in zip(self.paths, (i, self.m - 1 - j)):
            for t, a in enumerate(rows):
                dest = (
                    internal[t] if t < target else exits[t] if t == target else internal[t - 1]
                )
                pair(a, dest)

        for k, ((U, W, helpers, X, Y, p, q), delta, piv) in enumerate(
            zip(self.parts, signs, pivots, strict=True)
        ):
            u, x, w, z, a, y, c, f = piv
            if delta == 1:
                pair(a, x)
                pair(w, y)
                point(u, self.pos[u, x])
                point(z, self.pos[w, z])
            elif delta == -1:
                pair(u, c)
                pair(f, z)
                point(x, self.pos[u, x])
                point(w, self.pos[w, z])
            else:
                assert delta == 0
            for A, B in ((U, X + [p, q]), (W, Y), (helpers, X + Y + [p, q])):
                left = [v for v in A if out[v] is None]
                right = [v for v in B if out[v] is None]
                if A == helpers:
                    if k == i:
                        right.append(self.hub[0])
                    if k == j:
                        right.append(self.hub[1])
                assert len(left) <= len(right)
                for q0, z0 in zip(left, right):
                    pair(q0, z0)
        assert None not in out
        return tuple(out)

    def check(self, assignment, blocks):
        by = {}
        defect = Counter()
        red = 0
        for v, i in enumerate(assignment):
            a, c, t = self.edges[i]
            assert v == a or v == c
            for u in (a, c):
                assert by.setdefault((blocks[v], u), i) == i
            defect[i] += 1 if v == a else -1
            if v == a:
                red += t
        return red, {i: z for i, z in defect.items() if z}

    def signature(self, assignment, labels):
        return tuple(
            sum(
                labels[i][0 if v == self.edges[i][0] else 1][j]
                for v, i in enumerate(assignment)
            )
            for j in range(len(labels[0][0]))
        )

    def collision(self, blocks, labels):
        """Find an equal-cardinality collision by a small finite sumset DP."""
        pivot = self.pivots(blocks)
        k = len(labels[0][0])
        zero = (0,) * k
        seen = {(0, zero): 0}
        for i, (u, x, w, z, *rest) in enumerate(pivot):
            d = tuple(
                a + b
                for a, b in zip(
                    labels[self.pos[u, x]][0], labels[self.pos[w, z]][1], strict=True
                )
            )
            new = seen.copy()
            for (size, s), bits in seen.items():
                key = (size + 1, tuple(a + b for a, b in zip(s, d, strict=True)))
                chosen = bits | (1 << i)
                if key in new:
                    signs = tuple(
                        ((chosen >> j) & 1) - ((new[key] >> j) & 1) for j in range(self.m)
                    )
                    return signs, pivot
                new[key] = chosen
            seen = new
        return None


def check_trial(i):
    rng = Random(691372 + i)
    m, b = 18, 1 + i % 6
    graph = Routes(m, b)
    blocks = [j // b for j in range(2 * graph.n)]
    rng.shuffle(blocks)
    labels = []
    unit = (1, 0)
    for a, c, w in graph.edges:
        left = tuple(rng.randrange(-2, 3) for _ in unit)
        labels.append((left, tuple(w * e - x for e, x in zip(unit, left, strict=True))))
    # At half cardinality each coordinate ranges over at most 8*(m/2)+1
    # integers. Hence an equal-cardinality collision must exist.
    assert comb(m, m // 2) > (8 * (m // 2) + 1) ** 2
    signs, pivot = graph.collision(blocks, labels)
    defects = []
    for r in (1, -1):
        j = signs.index(r)
        choice = graph.choose(j, j, [v * r for v in signs], pivot)
        red, d = graph.check(choice, blocks)
        assert graph.signature(choice, labels) == tuple((m - 1) * a for a in unit)
        assert red == m - 1 and d
        defects.append(d)
    assert defects[0] == {k: -v for k, v in defects[1].items()}
    return len(defects[0])
