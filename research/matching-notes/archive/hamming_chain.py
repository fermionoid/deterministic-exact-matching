"""Certified sparse splits and local interpolation from hamming_chain.md.
Graph vertices are 0..n-1. Edge IDs are original list indices.
('MOD', X, q, Z) is an obstruction to this method, not a negative answer.
Only the optional probe can additionally return ('UNKNOWN',).
"""
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd
if __package__:
    from .porosity import Graph
    from .augment_dual import dual
    from .general_cut import choose
else:
    from porosity import Graph
    from augment_dual import dual
    from general_cut import choose


class Chain(Graph):
    def circles(self, X, s):
        mate = {v: e for e in X for v in self.E[e][:2]}
        def end(e, x):
            u, v, _ = self.E[e]
            return x ^ u ^ v
        for head in sorted(X):
            # Only start at the smallest matched ID on the cycle.
            a, b, _ = self.E[head]
            stack = [(b, frozenset([head]), frozenset())]
            while stack:
                v, old, new = stack.pop()
                for e in self.inc[v]:
                    if e in X:
                        continue
                    y = end(e, v)
                    if y == a:
                        diff = old | new | {e}
                        yield (self.w(new)+self.E[e][2]-self.w(old), old, diff)
                    elif len(old) < s and mate[y] > head and mate[y] not in old:
                        stack.append((end(mate[y], y), old | {mate[y]}, new | {e}))

    def collect(self, X, s, m):
        if type(m) is not int or m < 1:
            raise ValueError('positive integer capacity required')
        tab = defaultdict(list)
        used = set()
        for h, old, diff in self.circles(X, s):
            if h and len(tab[h]) < m and used.isdisjoint(old):
                tab[h].append((old, diff))
                used.update(old)
        types = {k: v for k, v in tab.items() if len(v) == m}
        g = 0
        for h in types:
            g = gcd(g, abs(h))
        return types, g or s+1, self.vertices(used), tab

    def fill(self, X, tab, r):
        delta = r-self.w(X)
        states = {0: frozenset()}
        for h, row in tab.items():
            for old, diff in row:
                assert old <= X
                for k, change in list(states.items()):
                    states.setdefault(k+h, change | diff)
                if delta in states:
                    break
            if delta in states:
                break
        if delta not in states:
            return None
        Z = X ^ states[delta]
        assert self.w(Z) == r and len(Z)*2 == len(self.vertices(Z)) == len(self.V)
        return Z

    def combine(self, one, two):
        """The opposite-sign bridge in section 4. Input uses a common base."""
        # In a reduced-size probe, an entire denomination can be lost in
        # transit, even when all surviving rows are long.
        if gcd(*one) != 1 or gcd(*two) != 1:
            return {}
        p = max(map(abs, one))
        if p < max(map(abs, two)):
            one, two = two, one
            p = max(map(abs, one))
        small = defaultdict(list)
        classes = {0}
        while len(classes) < p:
            h = next(h for h in one
                     if not {(i+abs(h)) % p for i in classes} <= classes)
            small[h].append(one[h][len(small[h])])
            classes |= {(i+abs(h)) % p for i in classes}
        h = next(h for h in one if abs(h) == p)
        small[h] = one[h][:4*p+2]
        blocked = {e for row in small.values() for old, _ in row for e in old}
        for h, row in two.items():
            small[h].extend((old, diff) for old, diff in row if old.isdisjoint(blocked))
        return small

    def interpolate(self, seq, r, s, m, eps, *, probe=False):
        """Actual answers and MOD certificates are validated even in probe mode."""
        prev = None
        for X, Y in zip(seq, seq[1:]):
            self.stats["pair"] += 1
            tab, q, Z, all_rows = self.collect(X, s, m)
            if q != 1:
                A = self.fill(X, all_rows, r)
                if A is not None:
                    return "YES", A
                if max(len(Z), abs(self.w(X)-r)) <= eps*len(self.V):
                    return "MOD", X, q, Z
                if probe:
                    return ("UNKNOWN",)
                raise AssertionError("bad MOD bounds")
            same = {h: [(old, diff) for old, diff in row if old <= Y]
                    for h, row in tab.items()}
            same = {h: row for h, row in same.items() if row}
            for M in (X, Y):
                A = self.fill(M, same, r)
                if A is not None:
                    self.stats["single"] += 1
                    return "YES", A
            if prev and same and {h > 0 for h in prev}.isdisjoint(h > 0 for h in same):
                self.stats["bridge"] += 1
                # Rows transported from the preceding matching still contain
                # exactly the old X edges, since each such row avoided changes.
                if min(map(len, prev.values())) >= s and min(map(len, same.values())) >= s:
                    A = self.fill(X, self.combine(prev, same), r)
                    if A is not None:
                        return "YES", A
            prev = same
        if probe:
            return ("UNKNOWN",)
        raise AssertionError("lost the target interval")

    def path(self, A, B, blocks, D):
        """Return (path,None) or (None,(block,shore,capacity))."""
        owner = {x: U for U in blocks for x in U}
        old = {x: e for e in A for x in self.E[e][:2]}
        new = {x: e for e in B for x in self.E[e][:2]}
        M = set(A)
        seq = [A]
        for e in sorted(A-B):
            if e not in M:
                continue
            a, b, _ = self.E[e]
            U = owner[a]
            names = sorted(U)
            order = {v: i for i, v in enumerate(names)}
            ids = [i for i, (x, y, w) in self.E.items() if x in U and y in U]
            M.remove(e)
            while True:
                C = [(order[self.E[i][0]], order[self.E[i][1]], int(i not in M))
                     for i in ids]
                cur = {j for j, i in enumerate(ids) if i in M}
                y, z, W = dual(len(U), C, cur)
                L = len(set(W)-cur)
                if L > D//4:
                    S, cap, _ = choose(len(U), y, z, L)
                    return None, (U, frozenset(names[i] for i in S), cap)
                H = frozenset(M.difference(ids)) | {ids[j] for j in W}
                if H != seq[-1]:
                    seq.append(H)
                f = new[a]
                x, y, _ = self.E[f]
                c = x ^ y ^ a
                M.add(f)
                if c == b:
                    break
                g = old[c]
                M.remove(g)
                x, y, _ = self.E[g]
                a = x ^ y ^ c
            if M != seq[-1]:
                seq.append(frozenset(M))
        assert seq[-1] == B
        assert all(len(X-Y) <= D for X, Y in zip(seq, seq[1:]))
        return seq, None

    def decide(self, r, s, eps, *, probe=None):
        if not isinstance(r, int):
            raise ValueError("integer target required")
        eps = Fraction(eps)
        if not (isinstance(s, int) and s >= 1 and 0 < eps <= Fraction(1, 4)):
            raise ValueError("s >= 1 and 0 < eps <= 1/4 required")
        n = len(self.V)
        if n % 2 or not 0 <= r <= n//2:
            return ("NO",)
        D = int(eps*n//(200*s*s))
        C0 = 2*s*s+2*s
        m = 4*D+4*C0+4
        if probe is not None:
            D, C0, m = probe
            if any(type(v) is not int or v < 1 for v in (D, C0, m)):
                raise ValueError("bad probe")
        elif D < max(4000, 10*C0):
            self.stats["small"] += 1
            A = self.subset(self.V).get(r)
            return ("YES", A) if A is not None else ("NO",)

        def visit(fixed, blocks):
            self.stats["node"] += 1
            lo = hi = fixed
            for U in blocks:
                V = sorted(U)
                a = self.opt(V, lambda e: -self.E[e][2])
                if a is None:
                    return
                lo |= a
                hi |= self.opt(V, lambda e: self.E[e][2])
            a, b = self.w(lo), self.w(hi)
            if not a <= r <= b:
                return
            if r in (a, b):
                yield ("YES", lo if r == a else hi)
                return
            if min(r-a, b-r) <= C0:
                self.stats["pin"] += 1
                owner = {v: j for j, U in enumerate(blocks) for v in U}
                ids = [e for e, (x, y, _) in self.E.items()
                       if x in owner and owner[x] == owner.get(y)]
                sign = -1 if r-a <= b-r else 1
                for T in self.fixed(ids, 2*min(r-a, b-r)):
                    H = fixed | T
                    for U in blocks:
                        A = self.opt(sorted(U-self.vertices(T)), lambda e: sign*self.E[e][2])
                        if A is None:
                            break
                        H |= A
                    else:
                        if self.w(H) == r:
                            yield ("YES", H)
                            return
                return
            seq, split = self.path(lo, hi, blocks, D)
            if split is None:
                self.stats["path"] += 1
                right = next(i for i, X in enumerate(seq) if self.w(X) >= r+C0)
                left = max(i for i in range(right) if self.w(seq[i]) <= r-C0)
                window = seq[left:right+1]
                for X in window:
                    if self.w(X) == r:
                        yield ("YES", X)
                        return
                yield self.interpolate(window, r, s, m, eps, probe=probe is not None)
                return
            self.stats["cut"] += 1
            U, S, cap = split
            cut = [e for e, (x, y, _) in self.E.items()
                   if x in U and y in U and ((x in S) != (y in S))]
            rest = [V for V in blocks if V != U]
            for T in self.fixed(cut, cap):
                if len(T) % 2 != len(S) % 2:
                    continue
                used = self.vertices(T)
                extra = [V for V in (S-used, (U-S)-used) if V]
                yield visit(fixed | T, rest+extra)

        stack = [visit(frozenset(), [frozenset(self.V)])]
        while stack:
            nxt = next(stack[-1], None)
            if nxt is None:
                stack.pop()
            elif isinstance(nxt, tuple):
                return nxt
            else:
                stack.append(nxt)
        return ("NO",)
