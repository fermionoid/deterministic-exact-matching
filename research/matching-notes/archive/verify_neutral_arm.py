"""Independent finite checks of §110.2–4. Python 3.9+, no dependencies.
Enumerate simple arms on labelled vertices through order 5
and random larger ones. No calls to the parameterized matching procedure.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random


def subsets(S):
    S = tuple(sorted(S))
    for k in range(len(S) + 1):
        for t in combinations(S, k):
            yield frozenset(t)


def graph(n, E):
    V = frozenset(range(n))
    N = {v: set() for v in V}
    for a, b in E:
        N[a].add(b)
        N[b].add(a)

    @lru_cache(None)
    def maximum(S):
        if not S:
            return 0
        v = min(S)
        return max([maximum(S - {v})] +
                   [1 + maximum(S - {v, w}) for w in N[v] & S])

    @lru_cache(None)
    def pms(S):
        if not S:
            return ((),)
        v = min(S)
        return tuple(((v, w),) + m for w in N[v] & S for m in pms(S - {v, w}))

    def nbr(S):
        return frozenset().union(*(N[v] for v in S)) - S

    return V, nbr, maximum, pms


def strict(nbrs):
    return all(len(set().union(*(nbrs[i] for i in T))) > len(T)
               for T in subsets(range(len(nbrs))) if T)


def check_arm(instance, Y, stats, rng, force=False):
    K, nbr, maximum, pms = instance
    if not Y or not all(pms(K - {y}) for y in Y):
        return
    if any(pms(K - set(S)) for S in combinations(Y, 3)):
        return
    # Also check larger odd subsets, independently of the triple shortcut.
    assert all(not pms(K - S) for S in subsets(Y) if len(S) > 1)
    stats['arms'] += 1
    B = K - Y
    D = frozenset(v for v in B if maximum(B - {v}) == maximum(B))
    A = nbr(D) & B
    Z = B - A - D
    assert pms(Z)
    F = []
    rest = D
    while rest:
        f = frozenset([min(rest)])
        while nbr(f) & rest:
            f = f | (nbr(f) & rest)
        F.append(f)
        assert all(pms(f - {v}) for v in f)
        rest = rest - f
    assert len(F) == len(A | Y) - 1
    N = [nbr(f) for f in F]
    tight = set()
    for T in subsets(range(len(F))):
        U = set().union(*(N[i] for i in T))
        assert len(U) >= len(T)
        if len(U) == len(T):
            tight.update(T)
    U0 = frozenset().union(*(N[i] for i in tight))
    E0 = U0.union(*(F[i] for i in tight))
    if force:
        assert E0 == force
    if tight:
        stats['tight'] += 1
    assert not Y & E0 and len(U0) == len(tight) and pms(E0)
    assert not any(pms(E0 - S) for S in subsets(U0) if S)
    O = (A | Y) - U0
    groups = [f for i, f in enumerate(F) if i not in tight]
    normal = [nbr(f) & O for f in groups]
    assert strict(normal)
    assert all(len(set().union(*(J[i] for i in T))) > len(T)
               for J in [normal + [Y]]
               for T in subsets(range(len(J))) if T and len(T) < len(J))
    H = K - E0
    assert all(pms(H - {o}) for o in O)
    # Assign large point potentials, plus arbitrary signed fees on edges
    # forbidden in every single-outlet completion.
    base = {v: rng.randint(-10**25, 10**25) for v in H}
    support = {e for y in Y for P in pms(H - {y}) for e in P}
    assert all(e in support for o in O for P in pms(H - {o}) for e in P)
    fees = {(v, w): base[v] + base[w] + (0 if (v, w) in support else rng.randint(-50, 50))
            for v in H for w in nbr({v}) & H if v < w}
    cost = lambda P: sum(fees[e] for e in P)
    c0 = cost(pms(H - {min(Y)})[0])
    alpha = {o: c0 - cost(pms(H - {o})[0]) for o in O}
    for f in groups:
        beta = {cost(P) - alpha[o] for o in O & nbr(f) for P in pms(f | {o})}
        assert len(beta) == 1
        stats['single-cost equations'] += sum(len(pms(f | {o})) for o in O & nbr(f))


def sat(U, columns):
    if not columns:
        return not U
    return any(sat(U - {x}, columns[1:]) for x in columns[0] & U)


def check_mark(rng, stats):
    # First compute all three-label completions for signed odd cycles. Each
    # single exposure has its own compensating edge fee, yielding net 0.
    k = rng.choice((3, 5, 7, 9))
    E = {tuple(sorted((i, (i + 1) % k))) for i in range(k)}
    V, _, _, pms = graph(k, E)
    w = {e: rng.randrange(-7, 8) for e in E}
    fee = lambda P: sum(w[e] for e in P)
    a = {v: -fee(pms(V - {v})[0]) for v in V}
    n = rng.randrange(4, 8)
    O = frozenset(range(n))
    cols = [frozenset({i, rng.randrange(i)}) |
            {j for j in O if rng.random() < 0.27} for i in range(1, n)]
    t = rng.randrange(n - 1)
    N = cols[t]
    if len(N) < 3:
        return
    others = cols[:t] + cols[t + 1:]
    avail = {o: {v for v in V if rng.random() < .27} | {rng.randrange(k)} for o in N}

    def realizations(S):
        for P in product(*(avail[o] for o in S)):
            if len(set(P)) == 3:
                for Q in pms(V - set(P)):
                    yield sum(a[v] for v in P) + fee(Q)

    good = {frozenset((u, v)) for u, v in combinations(N, 2)
            if all(sat(O - {z}, others + [{u, v}]) for z in O)}
    assert all(any(u in pair for pair in good) for u in N)
    table = {frozenset(S): set(realizations(S)) for S in combinations(N, 3)}
    for triple, costs in table.items():
        for c in costs:
            stats['triple fees'] += 1
            stats['negative'] += c < 0
            stats['positive'] += c > 0
            if any(pair <= triple for pair in good):
                # Dedicated pair intersects the two marked labels once.
                pair = next(pair for pair in good if pair <= triple)
                marker = triple - {min(pair)}
            else:
                stats['exchange'] += 1
                # No internal pair can be used as the tree edge.
                z = next(iter(next(pair for pair in good if pair & triple) - triple))
                j = next(j for j in triple if frozenset((j, z)) in good
                         and c in table[(triple - {j}) | {z}])
                pair, marker = {j, z}, triple - {j}
            assert len(marker) == 2 and pair - marker
            assert all(c in table[marker | {v}] for v in pair - marker)


def main():
    rng = Random(101916)
    stats = Counter()
    for n in (1, 3, 5):
        for E in subsets(combinations(range(n), 2)):
            G = graph(n, E)
            for Y in subsets(G[0]):
                check_arm(G, Y, stats, rng)
    for _ in range(2500):
        n = rng.choice((7, 9, 11))
        prob = rng.uniform(.13, .65)
        G = graph(n, [e for e in combinations(range(n), 2) if rng.random() < prob])
        Y = frozenset(rng.sample(range(n), rng.randint(1, min(5, n))))
        check_arm(G, Y, stats, rng)
    # Second descent after expanding an older proxy, vertex order u,v,a,b,t,c,w.
    G = graph(7, [(2, 4), (3, 4), (2, 5), (5, 6), (2, 0), (3, 1), (0, 1)])
    check_arm(G, frozenset([0, 1]), stats, rng, force={5, 6})
    for _ in range(2500):
        check_mark(rng, stats)
    print(dict(stats))


if __name__ == '__main__':
    main()
