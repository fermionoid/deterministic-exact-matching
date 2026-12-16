"""Reverse direction of the kernel in degree-gap.md, Section 9.

Research draft · Awaiting independent review. Three vertices per input
vertex before adding the dense part. Every new edge is allowed.
"""

from dataclasses import dataclass

from degree_padding import validate
from general_search import perfect
from robust_search import underlying


@dataclass(frozen=True)
class LinearPadding:
    old_n: int
    original: tuple
    n: int
    edges: tuple
    left: frozenset | None
    gate: frozenset
    external: dict
    base: tuple

    def instance(self, t):
        return dict(n=self.n, edges=[list(e) for e in self.edges], r=2*t)

    def lift(self, matching):
        M = tuple(matching)
        t = validate(len(self.original), self.old_n, self.original, M)
        answer = list(self.base)
        for i in M:
            u, v, w = self.original[i]
            answer.extend((self.external[i], 2*u+w, 2*v+w))
        assert validate(len(self.edges), self.n, self.edges, answer) == 2*t
        return tuple(answer)

    def recover(self, ids):
        ids = tuple(ids)
        t = validate(len(self.edges), self.n, self.edges, ids)
        if t % 2 or self.gate.intersection(ids):
            raise ValueError("only even counts project")
        reverse = {j: i for i, j in self.external.items()}
        answer = tuple(reverse[j] for j in ids if j in reverse)
        if 2*validate(len(self.original), self.old_n, self.original, answer) != t:
            raise AssertionError("incorrect lift")
        return answer


def pad(n, edges, m=3, left=None):
    """Multiplicity of identical colored edges is irrelevant to feasibility."""
    if type(m) is not int or m < 3:
        raise ValueError("m must be at least three")
    E = tuple(tuple(e) for e in edges)
    H = underlying(n, E)
    if perfect(set(H), E, range(len(E))) is None:
        raise ValueError("first reject instances without an ordinary perfect matching")
    if left is not None:
        left = set(left)
        if not left <= set(H) or 2*len(left) != n or any(
                (u in left) == (v in left) for u, v, _ in E):
            raise ValueError("expected one shore of a balanced bipartite graph")

    # Ports 3x, 3x+1 have potentials zero and one. Center 3x+2 has one.
    out = []
    for x in range(n):
        out.extend(((3*x+2, 3*x+1, 0), (3*x+2, 3*x, 1)))
    link, external = {}, {}
    for i, (x, y, w) in enumerate(E):
        edge = (3*min(x, y)+w, 3*max(x, y)+w, 0)
        if edge not in link:
            link[edge] = len(out)
            out.append(edge)
        external[i] = link[edge]

    base, gate = [], set()

    def group(i):
        return range(3*n+i*m, 3*n+(i+1)*m)

    def join(A, B, diagonal):
        for i, u in enumerate(A):
            for j, v in enumerate(B):
                if diagonal and i == j:
                    base.append(len(out))
                out.append((u, v, 0))

    if left is None:
        S, T = group(0), group(1)
        join(S, T, True)
        for x in range(3*n):
            p = int(x % 3 != 0)
            out.extend((x, t, p) for t in T)
            gate.add(len(out))
            out.append((x, S[0], 1-p))
        order = 3*n+2*m
        shore = None
    else:
        U, V, X, Y = map(group, range(4))
        join(U, X, True)
        join(V, Y, True)
        join(V, X, False)
        gate.add(len(out))
        out.append((U[0], Y[0], 1))
        shore = set(U) | set(V)
        for x in range(3*n):
            first = (x//3 in left) != (x % 3 == 2)
            if first:
                shore.add(x)
            out.extend((x, v, int(x % 3 != 0)) for v in (X if first else V))
        shore = frozenset(shore)
        order = 3*n+4*m
    return LinearPadding(n, E, order, tuple(out), shore, frozenset(gate), external, tuple(base))
