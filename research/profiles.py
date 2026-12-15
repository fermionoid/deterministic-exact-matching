"""Exact Matching via the affine hull of red endpoint counts.

Inspired by NickGuAI's PR #1. The algorithm and the integer search here
are a separate implementation. See profiles.md for attribution and scope.
Requires NetworkX 3.x. Small dimensions are the intended use case.
"""
from dataclasses import dataclass
from itertools import combinations
from math import lcm

import networkx as nx

from integer_sections import (as_int, dot, image, integer_map, parity_maps,
                              plus, rref, slice_map, solve, times, transpose)


def pair(u, v):
    return (u, v) if u <= v else (v, u)


def _maximum(g):
    return tuple(sorted(pair(u, v) for u, v in nx.max_weight_matching(
        g, maxcardinality=True, weight="value")))


@dataclass(frozen=True)
class TwinGraph:
    """Base with constant vertices followed by groups of twin vertices.

    A link (i,j) adds all intergroup edges, or a clique for i=j.
    Each neighborhood gives that group's neighbors in the fixed base.
    """
    fixed: int
    edges: tuple
    neighborhoods: tuple
    links: tuple

    def expand(self, counts):
        if len(counts) != len(self.neighborhoods) or any(
                not isinstance(t, int) or t < 0 for t in counts):
            raise ValueError("invalid twin counts")
        g = nx.Graph()
        g.add_nodes_from(range(self.fixed+sum(counts)))
        g.add_edges_from(self.edges)
        groups = []
        pos = self.fixed
        for a, nbr in zip(counts, self.neighborhoods):
            vs = range(pos, pos+a)
            groups.append(vs)
            pos += a
            g.add_edges_from((v, w) for v in vs for w in nbr)
        for i, j in self.links:
            if i == j:
                g.add_edges_from(combinations(groups[i], 2))
            else:
                g.add_edges_from((v, w) for v in groups[i] for w in groups[j])
        return g, tuple(groups)

    def support(self, counts):
        """Return deficiency, an affine lower support slope, and a maximum matching.

        The support is valid on this nonnegative *parity class*. For a
        perfect matching the zero function is already a valid lower bound.
        """
        g, groups = self.expand(counts)
        best = _maximum(g)
        D = len(g)-2*len(best)
        if D == 0:
            return D, (0,)*len(counts), best

        # Compute the exposable vertices of Gallai-Edmonds. Test one per
        # nonempty class. Permuting twins preserves exposability.
        exposed = set()
        nodes = set(g)
        parts = [(v,) for v in range(self.fixed)] + list(groups)
        for orbit in parts:
            if orbit and len(_maximum(g.subgraph(nodes-{orbit[0]}))) == len(best):
                exposed.update(orbit)
        deleted = {u for v in exposed for u in g[v]} - exposed
        rest = g.subgraph(nodes-deleted)
        if sum(len(C) % 2 for C in nx.connected_components(rest))-len(deleted) != D:
            raise ArithmeticError("invalid barrier")
        loops = {i for i, j in self.links if i == j}
        a = []
        for i, orbit in enumerate(groups):
            if not orbit or orbit[0] in deleted:
                a.append(-1)
            elif i not in loops and not rest.degree[orbit[0]]:
                a.append(1)
            else:
                a.append(0)
        return D, tuple(a), best


def red_types(n, red):
    """Classes of equal red neighborhoods outside each pair. Blue edges are arbitrary."""
    adj = [set() for _ in range(n)]
    for u, v in red:
        adj[u].add(v)
        adj[v].add(u)
    groups, names = [], {}
    for u in range(n):
        if not adj[u]:
            continue
        for i, vertices in enumerate(groups):
            first = vertices[0]
            if adj[u]-{first} == adj[first]-{u}:
                break
        else:
            i = len(groups)
            groups.append([])
        groups[i].append(u)
        names[u] = i
    return tuple(map(tuple, groups)), tuple(sorted({pair(names[u], names[v]) for u, v in red}))


def _profile_span(t, optimize):
    """One ordinary weighted matching optimization per direction and sign."""
    root = optimize((0,)*t)
    if root is None:
        return None
    differences = []
    while True:
        rows, piv = rref(differences, t)
        for j in range(t):
            if j in piv:
                continue
            v = [int(i == j) for i in range(t)]
            for u, r in zip(piv, rows):
                v[u] = -r[j]
            h = as_int(times(lcm(*(x.denominator for x in v)), v))
            for obj in (h, times(-1, h)):
                point = optimize(obj)
                if dot(point, obj) > dot(root, obj):
                    differences.append(plus(point, root, -1))
                    break
            else:
                continue
            break
        else:
            return root, tuple(differences)


@dataclass(frozen=True)
class Result:
    yes: bool | None
    dimension: int | None
    counts: tuple | None
    witness: tuple | None
    stats: dict


class Profiles:
    """Rows are undirected edges (u,v,red), with zero-based vertices.

    Optional types are tuples of eligible vertex sets. A link (i,j)
    permits a red pair between any two distinct vertices in those types.
    All red pairs and only red pairs must be represented by the links.
    """

    def __init__(self, n, edges, types=None, links=None):
        if not isinstance(n, int) or n < 0:
            raise ValueError("bad order")
        self.n = n
        self.edges = tuple(tuple(e) for e in edges)
        self.indices = {}
        for number, (u, v, color) in enumerate(self.edges):
            if (not all(isinstance(i, int) and 0 <= i < n for i in (u, v))
                    or u == v or color not in (0, 1)):
                raise ValueError("invalid colored edge")
            self.indices.setdefault((*pair(u, v), color), number)
        blue = tuple(sorted((u, v) for u, v, flag in self.indices if not flag))
        red = {(u, v) for u, v, flag in self.indices if flag}
        if types is None and links is None:
            types, links = red_types(n, red)
        if types is None or links is None:
            raise ValueError("specify both types and links")
        self.types = tuple(tuple(sorted(set(vs))) for vs in types)
        if any(not vs or not set(vs) <= set(range(n)) for vs in self.types):
            raise ValueError("invalid eligibility set")
        t = len(self.types)
        self.links = tuple(sorted({pair(i, j) for i, j in links}))
        if any(not 0 <= i <= j < t for i, j in self.links):
            raise ValueError("invalid type link")
        self.options = {e: [()] for e in blue}
        covered = set()
        for i, j in self.links:
            for u in self.types[i]:
                for v in self.types[j]:
                    if u != v:
                        e = pair(u, v)
                        self.options.setdefault(e, []).append((i, j))
                        covered.add(e)
        if covered != red:
            raise ValueError("type links must represent exactly the red pairs")
        self.blue = TwinGraph(n, blue, self.types, ())
        self.red = TwinGraph(0, (), ((),)*t, self.links)
        self.calls = 0
        self.span = _profile_span(t, self._optimize) if n % 2 == 0 else None

    def _optimize(self, coeff):
        self.calls += 1
        graph = nx.Graph()
        graph.add_nodes_from(range(self.n))
        for (u, v), choices in self.options.items():
            val, opt = max((sum(coeff[j] for j in js), js) for js in choices)
            graph.add_edge(u, v, value=val, types=opt)
        result = _maximum(graph)
        if 2*len(result) != self.n:
            return None
        counts = [0]*len(self.types)
        for u, v in result:
            for i in graph[u][v]["types"]:
                counts[i] += 1
        return tuple(counts)

    def _restore(self, B, R):
        # Equate port copy numbers in the two perfect matchings.
        chosen = {}
        out = []
        for i, j in B:
            if j < self.n:
                out.append(self.indices[i, j, 0])
            else:
                chosen[j-self.n] = i
        for i, j in R:
            out.append(self.indices[pair(chosen[i], chosen[j])+(1,)])
        return tuple(sorted(out))

    def find(self, target, limit=None):
        """None in the yes field only means the optional dimension cap was exceeded."""
        stats = {"hull_calls": self.calls, "branches": 0, "profiles": 0}
        if not isinstance(target, int):
            raise ValueError("an integral target is required")
        if self.span is None or not 0 <= 2*target <= self.n:
            return Result(False, None, None, None, stats)
        data = slice_map(*self.span, 2*target)
        if data is None:
            return Result(False, None, None, None, stats)
        c, A, pivots = data
        d = len(pivots)
        if limit is not None and d > limit:
            return Result(None, d, None, None, stats)
        lattice = integer_map(c, A, d)
        if lattice is None:
            return Result(False, d, None, None, stats)
        for b, M in parity_maps(*lattice, d):
            stats["branches"] += 1
            box = []
            for j in pivots:
                box += [(M[j], len(self.types[j])-b[j]), (times(-1, M[j]), b[j])]
            witness = None

            def check(w):
                nonlocal witness
                y = image(b, M, w)
                for i, (a, options) in enumerate(zip(y, self.types)):
                    if a < 0:
                        return times(-1, M[i]), b[i]
                    if a > len(options):
                        return M[i], len(options)-b[i]
                stats["profiles"] += 1
                hits = []
                for family in (self.blue, self.red):
                    deficiency, slopes, best = family.support(y)
                    if deficiency:
                        normal = tuple(dot(col, slopes) for col in transpose(M))
                        return normal, dot(normal, w)-deficiency
                    hits.append(best)
                witness = self._restore(*hits)
                return None

            x = solve(d, box, check, stats)
            if x is not None:
                return Result(True, d, image(b, M, x), witness, stats)
        return Result(False, d, None, None, stats)


def ring(t):
    """A ring of blue K4s with one red edge to the next clique."""
    if t < 3:
        raise ValueError("use at least three cliques")
    edges = []
    for i in range(t):
        edges.extend((u, v, 0) for u, v in combinations(range(4*i, 4*i+4), 2))
        edges.append((4*i+1, 4*((i+1) % t), 1))
    return 4*t, tuple(edges)


def thick_ring(t, s):
    """s vertex-disjoint triangles on the left and s right vertices per layer."""
    if t < 3 or s < 1:
        raise ValueError("need at least three layers of positive width")
    edges = []
    for i in range(t):
        left = range(4*s*i, 4*s*i+3*s)
        right = range(4*s*i+3*s, 4*s*(i+1))
        nxt = 4*s*((i+1) % t)
        for u in range(left.start, left.stop, 3):
            edges.extend((a, b, 0) for a, b in combinations(range(u, u+3), 2))
        for v in right:
            edges.extend((a, v, 0) for a in left)
            edges.extend((v, b, 1) for b in range(nxt, nxt+3*s))
    return 4*t*s, tuple(edges)


if __name__ == "__main__":
    solver = Profiles(*thick_ring(8, 3))
    print("Types", len(solver.types), "affine dimension", len(solver.span[1]))
    for k in (0, 4, 8, 15, 16, 24, 32):
        result = solver.find(k)
        print(k, "yes" if result.yes else "no", "slice dimension", result.dimension,
              "tested profiles", result.stats["profiles"])
