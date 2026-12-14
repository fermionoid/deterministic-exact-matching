"""Second implementation of the local calculation in bvn3.md.

This file uses no other module from the project. It does not quotient
by row or column permutations. Enumerate link subsets before looking for
a base matching. Detect forbidden fractional solutions by permutations
of the vertices containing an odd cycle. Standard library only.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

I = range(3)
ROWS = (1, 2)
HH, TT = 0, 1
# Ordinary wires have names (row, column). A triangle side has name
# (3, j) if it is opposite triangle vertex j. Coordinates (name, rank,
# parity) refer to an internal endpoint, parity 0 first along the wire.
STREETS = tuple(product(I, repeat=2))
SIDES = tuple((3, j) for j in I)
ALL = STREETS + SIDES
L = ((0, 1, 0), (0, 0, 1), (1, 0, 0))


def ensure(test, *data):
    if not test:
        raise AssertionError(data)


def orders(names, bits):
    """Ordered partitions by surjections, separately on each wire."""
    distinct = sorted(set(names))
    sizes = [names.count(n) for n in distinct]
    options = []
    for m in sizes:
        options.append([perm for perm in product(range(m), repeat=m)
                        if set(perm) == set(range(max(perm)+1))])
    for assignments in product(*options):
        ranks = {n: iter(a) for n, a in zip(distinct, assignments)}
        ports = tuple((n, next(ranks[n]), b) for n, b in zip(names, bits))
        if len(set(ports)) == len(names):
            yield ports


def model(tri, contacts):
    # The first three vertices are the columns. Triangle vertices, when
    # present, are 5,6,7. Give the base matching its independent costs.
    m = 8 if tri else 6
    labels = {}
    paths, cities = [], {}
    for i, j in ALL if tri else STREETS:
        if i == 3:
            a, b, w = 5+(j+1) % 3, 5+(j+2) % 3, 0
        else:
            a = (5+j if i == 0 else 2+i) if tri else 3+i
            b, w = j, L[i][j]
        path = [a]
        for k in sorted({p for name, p, _ in contacts if name == (i, j)}):
            cities[(i, j), k] = (m, m+1)
            path.extend((m, m+1))
            m += 2
        path.append(b)
        paths.extend(zip(path, path[1:]))
        labels[path[-2], b] = w
    pts = [cities[name, rank][bit] for name, rank, bit in contacts]
    cable = list(zip(pts[::2], pts[1::2]))
    return m, cities, paths, labels, cable


def compatible(instance):
    n, _, paths, labels, cable = instance
    # Every choice of cables is made *first*. Unused cables are absent.
    nbr = [[] for _ in range(n)]
    for u, v in paths:
        w = labels.get((u, v), 0)
        nbr[u].append((v, w))
        nbr[v].append((u, w))

    @lru_cache(None)
    def sums(mark):
        if mark == 0:
            return frozenset([0])
        x = mark.bit_length()-1
        return frozenset((s+w) % 3 for y, w in nbr[x] if mark & (1 << y)
                         for s in sums(mark-(1 << x)-(1 << y)))

    ok = set(product(I, repeat=len(cable)))
    for mask in product((0, 1), repeat=len(cable)):
        blocked = [u for take, pair in zip(mask, cable) if take for u in pair]
        ensure(len(blocked) == len(set(blocked)))
        s = sums((1 << n)-1-sum(1 << u for u in blocked))
        ok = {a for a in ok if (2-sum(b*c for b, c in zip(mask, a))) % 3 not in s}
    return ok


def odd_permutation(n, edges):
    """Is there a supported permutation with an odd cycle?"""
    a = [0] * n
    for x, y in edges:
        a[x] |= 1 << y
        a[y] |= 1 << x

    @lru_cache(None)
    def visit(free, root, end, odd, found):
        if root == -1:
            if not free:
                return found
            v = free.bit_length()-1
            return visit(free ^ (1 << v), v, v, True, found)
        if a[end] & (1 << root):
            if visit(free, -1, -1, False, found or odd):
                return True
        reach = a[end] & free
        while reach:
            bit = reach & -reach
            if visit(free ^ bit, root, bit.bit_length()-1, not odd, found):
                return True
            reach ^= bit
        return False

    result = visit((1 << n)-1, -1, -1, False, False)
    visit.cache_clear()
    return result


def bad(instance, compressed=()):
    n, cities, paths, _, cable = instance
    edges = paths+cable
    omit = []
    for name in compressed:
        cell, = [p for (w, _), p in cities.items() if w == name]
        omit.append([i for i, edge in enumerate(edges) if len(set(edge) & set(cell)) == 1])
        ensure(len(omit[-1]) == 4)
    return any(odd_permutation(n, [e for i, e in enumerate(edges) if i not in drop])
               for drop in product(*omit))


def pairs():
    stat = Counter()
    for u, v, x, y in product(STREETS, repeat=4):
        for a, b, q, p in orders((u, v, x, y), (TT, TT, HH, HH)):
            g = model(False, (a, b, q, p))
            if bad(g):
                stat['odd'] += 1
                continue
            stat['survive'] += 1
            if u[0] != v[0]:
                ensure(x[1] == y[1])
                continue
            r = u[0]
            hits = sum(k == i and l >= j for k, l, _ in (a, b)
                       for i, j, _ in (q, p))
            ensure(hits)
            alt = [n for n in (x, y) if n[0] != r]
            if alt:
                (s, t), = alt
                ensure(hits == 1)
                req = (L[r][t]-L[s][t]) % 3
            else:
                req = 0
            ensure({(g+h) % 3 for g, h in compatible(g)} == {req}, (a, b, q, p))
    return stat


def crossings():
    stat = Counter()
    for r, s, i, t, j, h, ell in product(I, repeat=7):
        if s == r or t == j:
            continue
        w = (s, t)
        names = ((r, i), (r, ell), (r, i), w, w, (h, j))
        for v in orders(names, (TT, TT, HH, HH, TT, HH)):
            if (v[0][1] < v[2][1] or (ell == i and v[1][1] >= v[2][1])
                    or v[3][1] != v[4][1]):
                continue
            g = model(False, v)
            if compatible(g):
                ensure(bad(g, [w]), v)
                stat['odd'] += 1
            else:
                stat['labels'] += 1
    return stat


def single():
    stat = Counter()
    # Include the same-cell case as well as distinct cells. A parallel
    # edge replacing a reference pair must have cost zero.
    for u, v in combinations([(w, k, b) for w in ALL for k in range(2)
                              for b in (HH, TT)], 2):
        if (u[1] or v[1]) and (u[0] != v[0] or u[1] == v[1]):
            continue
        g = model(True, (u, v))
        if bad(g):
            stat['odd'] += 1
            continue
        stat['survive'] += 1
        possible = {a for a, in compatible(g)}
        (i, j), _, a = u
        (k, h), _, b = v
        D = 0
        if i != 3 and k == 3:
            ensure(a == HH or i == 0)
            D = L[0][j]-L[i][j]
        elif i != 3:
            ensure(a == TT or b == TT)
            if a != b:
                D = (L[i][h]-L[k][h]) if b == HH else (L[k][j]-L[i][j])
            elif i or k:
                ensure({i, k} == set(ROWS))
                continue
        ensure(possible == {D % 3}, u, v, possible)
    return stat


def other():
    stat = Counter()
    for r, i, j, k in product(ROWS, I, I, I):
        u, v, w = (r, i), (3-r, j), (3-r, k)
        for p in orders((u, v, w, u), (TT, TT, TT, HH)):
            if p[0][1] == p[3][1]:
                ensure(bad(model(True, p), (u,)), p)
                stat['odd'] += 1
    return stat


def final():
    stat = Counter()
    offer = [(name, side) for name in ALL if name[0] in (0, 3)
             for side in ((TT,) if name[0] == 0 else (HH, TT))]
    for r, i, j, (x, dx), (y, dy) in product(ROWS, I, I, offer, offer):
        u, v = (r, i), (3-r, j)
        for p in orders((u, v, x, u, y, v), (TT, TT, dx, HH, dy, HH)):
            if p[0][1] or p[1][1] or p[3][1] or p[5][1]:
                continue
            g = model(True, p)
            ok = compatible(g)
            if not ok:
                stat['labels'] += 1
            elif bad(g, (u, v)):
                stat['odd'] += 1
            else:
                stat['order'] += 1
                ensure(bad(g), p)
                # In each reverse order there is a simultaneous pair of
                # straight routings. Its residue alone must eliminate all
                # assignments that also admit the four single routings.
                for k in (3, 5):
                    z = list(p)
                    z[k] = z[k][0], 1, HH
                    ensure(not (compatible(model(True, z)) & ok), z)
    return stat


if __name__ == "__main__":
    for f in (pairs, crossings, single, other, final):
        s = f()
        print(f.__name__, sum(s.values()), dict(s), flush=True)
