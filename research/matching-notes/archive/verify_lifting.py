"""Finite exact checks of §3. Python 3.9+, no dependencies.

Edge costs are relative to a fixed diagonal matching of cost zero.
All candidate matchings and all adjacent pairs are enumerated.
"""
from collections import Counter, deque
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from random import Random


def plus(a, b, k=1):
    return tuple(x + k*y for x, y in zip(a, b))


def reduce_by(row, pivots):
    """Fraction-free elimination. A zero result is exact rational membership."""
    for i, basis in sorted(pivots.items()):
        if row[i]:
            row = plus(tuple(x*basis[i] for x in row), basis, -row[i])
            g = gcd(*row)
            if g > 1:
                row = tuple(x//g for x in row)
    return row


def relations(S, length):
    zero = (0,)*len(S)
    symbol = {0: zero}
    for i, h in enumerate(S):
        symbol[h] = tuple(int(j == i) for j in range(len(S)))
        symbol[-h] = tuple(-x for x in symbol[h])
    pivots = {}
    # Split any signed relation into <=2 and <=3 terms with equal scalar sums.
    left = {}
    for d in range(1, 1+(length+1)//2):
        for terms in combinations_with_replacement(symbol, d):
            h = sum(terms)
            if h not in left and 2*d > length:
                continue
            row = symbol[terms[0]]
            for t in terms[1:]:
                row = plus(row, symbol[t])
            if h not in left:
                left[h] = row
                continue
            diff = plus(row, left[h], -1)
            if any(diff):
                out = reduce_by(diff, pivots)
                if any(out):
                    pivots[next(i for i, x in enumerate(out) if x)] = out
                    if len(pivots) == len(S)-1:
                        return symbol, pivots
    return symbol, pivots


def matchings(n, E, prefix=()):
    i = len(prefix)
    if i == n:
        yield prefix
    for j in range(n) if i < n else ():
        if j not in prefix and (i, j) in E:
            yield from matchings(n, E, prefix+(j,))


def adjacent(p, q):
    dist = sum(i != j for i, j in zip(p, q))
    a = next(i for i, j in enumerate(q) if p[i] != j)
    b = a
    for _ in range(dist):
        b = p.index(q[b])
        if b == a:
            return _+1 == dist
    raise AssertionError("invalid permutation")


def path(start, end, edges, inside):
    queue = deque([(start, [])])
    seen = {start}
    while queue:
        v, route = queue.popleft()
        for arc in edges:
            i, j = arc
            if i != v:
                continue
            if j in end:
                return route+[arc]
            if j not in seen and j in inside:
                seen.add(j)
                queue.append((j, route+[arc]))
    raise AssertionError("generator must produce a strongly connected graph")


def build_ears(n, E, symbol):
    zero = symbol[0]
    assigned = {}
    old = {0}
    left = [arc for arc in E if arc[0] != arc[1]]
    while left:
        arc = next(a for a in left if a[0] in old)
        ear = [arc]
        if arc[1] not in old:
            ear += path(arc[1], old, left, set(range(n))-old)
        s, t = arc[0], ear[-1][1]
        ret = [] if s == t else path(t, {s}, assigned, old)
        cost = symbol[sum(E[a] for a in ear+ret)]
        for a in ret:
            cost = plus(cost, assigned[a], -1)
        for a in ear:
            old.add(a[1])
            left.remove(a)
            assigned[a] = zero
        assigned[arc] = cost
    for i in range(n):
        assigned[i, i] = zero
    return assigned


def test(n, E, length=5):
    pm = list(matchings(n, E))
    w = [sum(E[a] for a in enumerate(p)) for p in pm]
    pairs = [(i, j) for i, j in combinations(range(len(pm)), 2) if adjacent(pm[i], pm[j])]
    S = sorted({abs(w[j]-w[i]) for i, j in pairs}-{0})
    symbol, pivots = relations(S, length)
    costs = build_ears(n, E, symbol)
    values = []
    for p in pm:
        row = symbol[0]
        for arc in enumerate(p):
            row = plus(row, costs[arc])
        values.append(row)
    for i, j in pairs:
        err = plus(plus(values[j], values[i], -1), symbol[w[j]-w[i]], -1)
        if any(reduce_by(err, pivots)):
            raise AssertionError((n, E, pm[i], pm[j], S, err, length))
    return Counter(graphs=1, pairs=len(pairs), multidimensional=int(len(S)-len(pivots)>1))


def main():
    rng = Random(20261212)
    totals = Counter()
    # Exhaust all absent / weight 1 / weight 17 options for off-diagonals
    # on three vertices, retaining a strongly connected arc graph.
    for state in product((None, 1, 17), repeat=6):
        E = {(i, i): 0 for i in range(3)}
        E.update({a: x for a, x in zip(((i, j) for i in range(3) for j in range(3)
                                      if i != j), state) if x is not None})
        if all(any((i, j) in E for j in range(3) if j != i) and
               any((j, i) in E for j in range(3) if j != i) for i in range(3)):
            totals.update(test(3, E))
    print("exhaustive n=3", totals, flush=True)
    totals = Counter()
    for n in range(4, 9):
        for _ in range(80):
            vertices = list(range(n))
            rng.shuffle(vertices)
            arcs = list(zip(vertices, vertices[1:]+vertices[:1]))
            rest = [(i, j) for i in vertices for j in vertices if i != j and (i, j) not in arcs]
            arcs.extend(rng.sample(rest, min(len(rest), rng.randint(1, 5))))
            rng.shuffle(arcs)
            E = {(i, i): 0 for i in vertices}
            E.update({a: rng.choice([-1009, -17, -1, 0, 1, 17, 1009]) for a in arcs})
            totals.update(test(n, E))
    print("seeded n=4..8", totals)


if __name__ == "__main__":
    main()
