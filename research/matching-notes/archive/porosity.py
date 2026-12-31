"""Reference implementation of porosity_algorithm.md. No floating point.
The constants in (2) are deliberately very loose. On small expanding inputs
the formal algorithm uses the subset fallback, not the large-n center branch.
All matching witnesses are frozensets of original edge indices.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from operator import index

import networkx as nx


def norm(row):
    return sum(x*x for x in row)


def inner(row, s):
    return sum(x*y for x, y in zip(row, s))


def exact_signs(rows, ell, *, force=False):
    """Integer common scale for P-J. Use exact conditional moments if needed."""
    n = len(rows)
    phi = sum(map(norm, rows))
    k = 4*ell
    assert phi > 0
    diffs = [(i, j, tuple(x-y for x, y in zip(rows[i], rows[j])))
             for i, j in combinations(range(n), 2) if rows[i] != rows[j]]

    def ok(s):
        u = [inner(row, s) for row in rows]
        return 2*norm(u) >= phi and all(
            (u[i]-u[j])**2 <= 8*k*norm(w) for i, j, w in diffs)

    if not force:
        for i in range(n):
            s = tuple(1 if j == i else -1 for j in range(n))
            if ok(s):
                return s
        for row in rows:
            s = tuple(1 if v >= 0 else -1 for v in row)
            if ok(s):
                return s
    # Term weight times expected even power of (fixed prefix + random suffix).
    terms = [(a, 2, Fraction(1, phi)) for a in rows]
    terms.extend((a, 2*k, Fraction(-n, (8*k*norm(a))**k))
                 for _, _, a in diffs)
    data = []
    for a, order, weight in terms:
        # suffix[j][r] is the 2r-th moment on coordinates j..n-1.
        suffix = [None]*(n+1)
        suffix[n] = [1]+[0]*(order//2)
        for j in reversed(range(n)):
            suffix[j] = [
                sum(comb(2*r, 2*b)*a[j]**(2*(r-b))*suffix[j+1][b]
                    for b in range(r+1))
                for r in range(order//2+1)]
        data.append((a, order, weight, suffix))

    def expectation(j, sign):
        ans = 0
        for t, (a, order, weight, suffix) in enumerate(data):
            b = prefixes[t]+sign*a[j]
            m = sum(comb(order, 2*r)*b**(order-2*r)*v
                    for r, v in enumerate(suffix[j+1]))
            ans += weight*m
        return ans

    prefixes = [0]*len(data)
    signs = []
    for j in range(n):
        sign = 1 if expectation(j, 1) >= expectation(j, -1) else -1
        signs.append(sign)
        for t, (a, _, _, _) in enumerate(data):
            prefixes[t] += sign*a[j]
    assert ok(signs)
    return tuple(signs)


def params(n, d, h):
    ell = (n+1).bit_length()
    b, C = 2*d, 10**6*d**4
    L = 2000*(40000*d**3)**7*ell
    a0, a = 10*b*(L+1), 20*b*(L+1)*h
    R0, R = 2*b*(a0+L), 2*b*(a+L)
    def radius(q):
        return 4*b*C*(q*R0+1)*(a0+1)
    J = radius(R)
    K = 4*J+2*R+2
    ok = (h*(J+R) <= n and
          4*h*b*C*(R*R*K+1)*(a+1) <= n)
    return ok, R, radius


def scale(n):
    ell = (n+1).bit_length()
    lo, hi = 1, 1 << ((n.bit_length()+442)//443)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if (mid*ell*ell)**443 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def table_tasks(root, step, memoize=False):
    """Drive child-table requests without nesting Python calls."""
    memo = {}
    stack = [(root, step(root))]
    value = None
    while stack:
        key, job = stack[-1]
        try:
            child = job.send(value)
        except StopIteration as done:
            value = done.value
            stack.pop()
            if memoize:
                memo[key] = value
        else:
            if child in memo:
                value = memo[child]
            else:
                stack.append((child, step(child)))
                value = None
    return value


class Graph:
    def __init__(self, n, edges):
        n = index(n)
        if n < 0:
            raise ValueError("negative order")
        self.V = tuple(range(n))
        self.E = {}
        self.inc = [[] for _ in self.V]
        seen = set()
        for i, edge in enumerate(edges):
            u, v, w = map(index, edge)
            u, v = sorted((u, v))
            if not (0 <= u <= v < n and w in (0, 1)):
                raise ValueError("invalid edge")
            if u != v and (u, v, w) not in seen:
                seen.add((u, v, w))
                self.E[i] = (u, v, w)
                self.inc[u].append(i)
                self.inc[v].append(i)
        self.stats = Counter()

    def vertices(self, M):
        return frozenset(x for e in M for x in self.E[e][:2])

    def w(self, M):
        return sum(self.E[i][2] for i in M)

    def opt(self, V, price):
        """Maximum weight, after requiring a perfect matching."""
        self.stats["opt"] += 1
        G = nx.Graph()
        G.add_nodes_from(V)
        for e, (u, v, _) in self.E.items():
            if u in G and v in G:
                p = price(e)
                if not G.has_edge(u, v) or p > G[u][v]["weight"]:
                    G.add_edge(u, v, weight=p, eid=e)
        A = nx.max_weight_matching(G, maxcardinality=True)
        if 2*len(A) < len(V):
            return None
        return frozenset(G[u][v]["eid"] for u, v in A)

    def mix(self, V, h, *, force=False):
        """Return (S, mu) or (None, list of perfect matchings)."""
        n = len(V)
        assert n >= 2 and n % 2 == 0 and h >= 1
        ell = (n+1).bit_length()
        rows = [tuple(n*int(i == j)-1 for j in range(n)) for i in range(n)]
        denom = n
        pos = {v: i for i, v in enumerate(V)}
        family = []
        while 16*sum(map(norm, rows)) >= denom**2:
            s = exact_signs(rows, ell, force=force)
            u = {v: inner(rows[i], s) for i, v in enumerate(V)}
            high = sorted(V, key=lambda x: -u[x])
            for order in (high, high[::-1]):
                S = set()
                def cross(e):
                    x, y, _ = self.E[e]
                    return int((x in S) != (y in S))
                for v in order[:n//2]:
                    S.add(v)
                    A = self.opt(V, cross)
                    mu = sum(map(cross, A))
                    if h*mu < len(S):
                        return frozenset(S), mu
            def price(e):
                x, y, _ = self.E[e]
                return (u[x]-u[y])**2
            M = self.opt(V, price)
            E = sum(map(price, M))
            assert norm(u.values()) <= 512*h**3*ell*E
            family.append(M)
            assert len(family) <= 2**20*h**3*ell**3
            for e in M:
                a, b, _ = self.E[e]
                i, j = pos[a], pos[b]
                rows[i] = rows[j] = tuple(x+y for x, y in zip(rows[i], rows[j]))
            denom *= 2
        return None, family

    def fixed(self, edges, lim):
        """All matchings in the edge list, up to lim edges."""
        stack = [(0, frozenset(), frozenset())]
        yield frozenset()
        while stack:
            i, sol, used = stack.pop()
            if len(sol) >= lim:
                continue
            for j in range(i, len(edges)):
                e = edges[j]
                a, b, _ = self.E[e]
                if a not in used and b not in used:
                    stack.append((j+1, sol, used))
                    bigger = sol | {e}
                    yield bigger
                    stack.append((j+1, bigger, used | {a, b}))
                    break

    def endpoint(self, V, r, low, high):
        sign = -1 if r-low <= high-r else 1
        cap = 2*min(r-low, high-r)
        E = [e for e, (x, y, _) in self.E.items() if x in V and y in V]
        for D in self.fixed(E, cap):
            rest = tuple(sorted(set(V)-self.vertices(D)))
            A = self.opt(rest, lambda e: sign*self.E[e][2])
            if A is not None and self.w(D | A) == r:
                return D | A
        return None

    def perfect(self, U):
        stack = [(U, frozenset())]
        while stack:
            U, sol = stack.pop()
            if not U:
                yield sol
                continue
            a = min(U)
            for e in reversed(self.inc[a]):
                x, y, _ = self.E[e]
                if x in U and y in U:
                    stack.append((U-{x, y}, sol | {e}))

    def near(self, X, radius, reserved=frozenset()):
        changeable = sorted(e for e in X if self.vertices([e]).isdisjoint(reserved))
        for k in range(min(radius, len(changeable))+1):
            for D in combinations(changeable, k):
                for T in self.perfect(self.vertices(D)):
                    if T.isdisjoint(D):
                        yield X.difference(D) | T

    def center(self, xmin, r, R, radius):
        """Requires (2). A union of disjoint cycles is also a valid move."""
        J = radius(R)
        K = 4*J+2*R+2
        X = xmin
        def improve(X, reserved=frozenset()):
            return next(Y for Y in self.near(X, R//2, reserved)
                        if self.w(Y) > self.w(X))
        while self.w(X) < r-J-R:
            X = improve(X)
        assert J <= r-self.w(X) <= J+R
        pool, reserved = {}, frozenset()
        for _ in range(R*K):
            Z = improve(X, reserved)
            u = self.w(Z)-self.w(X)
            used = self.vertices(X-Z)
            reserved |= used
            row = pool.setdefault(u, [])
            row.append((used, X ^ Z))
            if len(row) >= K:
                break
        assert len(row) >= K
        Y = next((A for A in self.near(X, radius(u))
                  if (r-self.w(A)) % u == 0), None)
        if Y is None:
            return None
        blocked = self.vertices(X-Y)
        need = (r-self.w(Y))//u
        assert 0 <= need <= 2*J+R
        for used, diff in row:
            if need and not (used & blocked):
                Y ^= diff
                need -= 1
        assert not need and self.w(Y) == r
        return Y

    def subset(self, V):
        def rec(U):
            if not U:
                return {0: frozenset()}
            out = {}
            a = min(U)
            for e in self.inc[a]:
                x, y, w = self.E[e]
                if x in U and y in U:
                    child = yield U-{x, y}
                    for j, M in child.items():
                        out.setdefault(j+w, M | {e})
            return out
        return table_tasks(frozenset(V), rec, memoize=True)

    def solve(self, V=None):
        """Exact full spectrum and witnesses, in the order of the proof."""
        return table_tasks(self.V if V is None else tuple(V), self._step)

    def _step(self, V):
        n = len(V)
        if not n:
            return {0: frozenset()}
        if n % 2:
            return {}
        # Avoid building the mixing matrices for large constant-cost cases.
        xmin = self.opt(V, lambda e: -self.E[e][2])
        if xmin is None:
            return {}
        if n >= 24:
            xmax = self.opt(V, lambda e: self.E[e][2])
            if self.w(xmin) == self.w(xmax):
                return {self.w(xmin): xmin}
        h = scale(n)
        S, data = self.mix(V, h)
        out = {}
        if S is not None:
            self.stats["cut"] += 1
            E = [e for e, (x, y, _) in self.E.items()
                 if x in V and y in V and (x in S) != (y in S)]
            for D in self.fixed(E, data):
                self.stats["branch"] += 1
                U = set(V)-self.vertices(D)
                left = yield tuple(sorted(U & S))
                right = yield tuple(sorted(U-S))
                for i, M in left.items():
                    for j, A in right.items():
                        out.setdefault(i+j+self.w(D), M | A | D)
            return out
        self.stats["expand"] += 1
        ok, R, radius = params(n, len(data)+2, h)
        if not ok:
            self.stats["subset"] += 1
            return self.subset(V)
        xmax = self.opt(V, lambda e: self.E[e][2])
        low, high = self.w(xmin), self.w(xmax)
        for r in range(low, high+1):
            if h*min(r-low, high-r) >= 2*n:
                self.stats["center"] += 1
                M = self.center(xmin, r, R, radius)
            else:
                self.stats["endpoint"] += 1
                M = self.endpoint(V, r, low, high)
            if M is not None:
                out[r] = M
        return out
