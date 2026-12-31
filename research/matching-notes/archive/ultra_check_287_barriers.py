"""Independent exact tests of sections 5.1-5.3 of partial_force.md.
Physical edge ids 0..n/2-1 are the consecutive baseline pairs.
All minors are compared as integer polynomials, without evaluation.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random


def idx(bits):
    while bits:
        a = bits & -bits
        yield a.bit_length() - 1
        bits ^= a


def subsets(bits):
    b = bits
    while True:
        yield b
        if not b:
            return
        b = (b - 1) & bits


def minimal(univ, lost):
    if not lost:
        return [0]
    assert all(univ & l for l in lost)
    best = univ.bit_count() + 1
    res = []
    for b in subsets(univ):
        if b.bit_count() <= best and all(b & l for l in lost):
            if b.bit_count() < best:
                best = b.bit_count()
                res = []
            res.append(b)
    return res


def product(p, q):
    d = Counter()
    for a, sa in p.items():
        for b, sb in q.items():
            d[a | b, a & b] += sa * sb
    return {k: v for k, v in d.items() if v}


def components(points, edges, allowed):
    groups = [1 << j for j in idx(points)]
    for e in idx(allowed):
        uv = edges[e]
        if uv & ~points:
            continue
        rest = []
        for g in groups:
            if g & uv:
                uv |= g
            else:
                rest.append(g)
        groups = rest + [uv]
    return groups


def test(n, extra, weight, q, counts):
    pairs = n // 2
    es = [(2*i, 2*i+1) for i in range(pairs)] + extra
    assert len(weight) == len(es)
    edges = [(1 << a) | (1 << b) for a, b in es]
    V, M, E = (1 << n) - 1, (1 << pairs) - 1, (1 << len(es)) - 1
    inc = [[] for _ in range(n)]
    for e, (a, b) in enumerate(es):
        inc[a].append((e, b))
        inc[b].append((e, a))

    @lru_cache(None)
    def pf(points):
        if not points:
            return {0: 1}
        a = next(idx(points))
        d = {}
        for e, b in inc[a]:
            if points >> b & 1:
                # Expansion at the least remaining vertex.
                neg = (points & ((1 << b)-1)).bit_count() % 2 == 0
                for x, v in pf(points ^ edges[e]).items():
                    d[x | (1 << e)] = -v if neg else v
        return d

    @lru_cache(None)
    def cof(x, t):
        flip = (-1 if (x+t) % 2 == 0 else 1) * (-1 if x > t else 1)
        return {a: flip*v for a, v in pf(V ^ (1 << x) ^ (1 << t)).items()}

    def rank2(i, U, inner):
        for a, b in combinations(idx(U), 2):
            if inner:
                counts['minor'] += 1
            u = product(cof(2*i, a), cof(2*i+1, b))
            v = product(cof(2*i, b), cof(2*i+1, a))
            if u != v:
                return True
            if inner and u:
                counts['nonzero_equal_products'] += 1
        return False

    @lru_cache(None)
    def cost(x):
        return sum(weight[e] for e in idx(x)) % q

    def local(p):
        return sum(1 << i for i in range(pairs) if edges[i] & p)

    counts['graphs'] += 1
    pm = pf(V)
    allowed = 0
    forced = S = M
    for x in pm:
        allowed |= x
        forced &= x
        if cost(x) == cost(M):
            S &= x
    allT = minimal(M, {M & ~x for x in pm if S & ~x})
    comps = components(V, edges, allowed)
    for i in idx(forced):
        counts['forced'] += 1
        for c in comps:
            if c & edges[i] == 0 and rank2(i, c, False):
                counts['rank2_to_component'] += 1
        nz = 0
        for Z in range(1 << n):
            if Z.bit_count() > pairs-1:
                continue
            parts = components(V ^ Z, edges, E ^ (1 << i))
            odd = [c for c in parts if c.bit_count() % 2]
            even = [c for c in parts if not c.bit_count() % 2]
            if len(odd) <= Z.bit_count():
                continue
            nz += 1
            counts['barriers'] += 1
            assert len(odd) == Z.bit_count()+2 and not (Z & edges[i])
            touched = [c for c in odd if edges[i] & c]
            other = [c for c in odd if not edges[i] & c]
            assert len(touched) == 2

            def exit_edge(c, x):
                out = [e for e in idx(x) if (edges[e] & c).bit_count() == 1]
                assert len(out) == 1
                return out[0]

            for x in pm:
                assert all(exit_edge(c, x) == i for c in touched)
                assert all(edges[exit_edge(c, x)] & Z for c in other)
                assert all(not any((edges[e] & c).bit_count() == 1
                                   for e in idx(x)) for c in even)
            base = [exit_edge(c, M) for c in other]
            exits = sum(1 << e for e in base)
            inner = even + [c & ~edges[i] for c in touched] + [
                c & ~edges[e] for c, e in zip(other, base)]
            assert len(set(base)) == Z.bit_count()
            for u in inner:
                assert local(u).bit_count()*2 == u.bit_count()
                assert not rank2(i, u, True), (es, i, Z, u)
            for u in even:
                assert all(not cof(a, t) for a in idx(edges[i]) for t in idx(u))
            for c in touched:
                a = next(idx(c & edges[i]))
                assert all(not cof(a, t) for t in idx(c & ~edges[i]))
            for c in other:
                for t in idx(c):
                    for a in idx(edges[i]):
                        merged = {x | y for x in pf(c ^ (1 << t))
                                  for y in pf((V ^ c) ^ (1 << a))}
                        assert set(cof(a, t)) == merged
                        counts['factorizations'] += 1
                        if merged:
                            counts['nonempty_factorizations'] += 1

            # Lift all bipartite choices. Retained exits only use M internally.
            opts = []
            for c, e0 in zip(other, base):
                choices = [(edges[e0] & Z, local(c))]
                for e in idx(E ^ (1 << e0)):
                    if edges[e] & c and edges[e] & Z:
                        for x in pf(c & ~edges[e]):
                            choices.append((edges[e] & Z, x | (1 << e)))
                opts.append(choices)
            fixed = M & ~exits
            for c in other:
                fixed &= ~local(c)
            aux = set()

            def expand(j, used, x):
                if j == len(opts):
                    assert used == Z and x in pm
                    aux.add(x)
                    return
                for z, y in opts[j]:
                    if not used & z:
                        expand(j+1, used | z, x | y)
            expand(0, 0, fixed)
            bad = {exits & ~x for x in aux if S & ~x}
            assert all(cost(x) != cost(M) for x in aux if S & ~x)
            counts['aux_choices'] += len(aux)
            counts['bad_aux_present'] += bool(bad)
            barriers = minimal(exits, bad)
            active = []
            extra_fix = 0
            for u in inner:
                mu = local(u)
                loss = {mu & ~x for x in pf(u) if S & mu & ~x}
                if loss:
                    active.append(mu)
                    extra_fix |= minimal(mu, loss)[0]
            for fix in barriers:
                for x in pm:
                    if fix & ~x:
                        continue
                    for c, e in zip(other, base):
                        if not (x >> e & 1):
                            assert not (S & local(c) & ~x)
                    if S & ~x:
                        counts['real_loss_despite_exit_fix'] += 1
                        assert extra_fix & ~x
                if len(active) == 1:
                    for T in allT:
                        assert (T & ~active[0]).bit_count() <= fix.bit_count()
                        counts['T_concentration'] += 1
        assert nz
    pf.cache_clear()
    cof.cache_clear()
    cost.cache_clear()
    return len(pm), S, allT[0].bit_count()


if __name__ == '__main__':
    rng = Random(287)
    for n, extra, w in [(6, [(2,5),(3,4),(0,3),(1,5)], [1,0,0,0]),
                        (8, [(0,3),(1,3),(2,4),(4,6),(5,7),(3,5)], [0,0,0,1,0,1]),
                        (14, [(0,9),(0,11),(1,5),(1,6),(2,6),(2,7),(2,8),(3,10),
                              (3,11),(3,12),(4,12),(4,13),(5,8),(6,13),(7,8),
                              (9,11),(10,12)], [int(i in (7,8,12,14,19)) for i in range(7,24)])]:
        tot = Counter()
        ret = test(n, extra, [0]*(n//2)+w, 2, tot)
        print("example", n, ret, dict(tot), flush=True)
        if n == 6:
            assert tot['rank2_to_component']
        if n == 8:
            assert tot['real_loss_despite_exit_fix'] and tot['bad_aux_present']
        if n == 14:
            assert ret == (19, 7, 3)
    tot = Counter()
    pairs = list(combinations(range(6), 2))
    for mask in range(1 << len(pairs)):
        extra = [pairs[i] for i in idx(mask)]
        test(6, extra, [rng.randrange(-8, 9) for _ in range(3+len(extra))],
             rng.randrange(2, 9), tot)
    print('six vertices', dict(tot), flush=True)
    tot = Counter()
    for n in [8,10,12]:
        for _ in range(40):
            r = rng.randrange(1, n//2)
            Z = {2*j+1 for j in range(1,r+1)}
            group = {0:0,1:1}
            for j in range(1, r+1):
                group[2*j] = j+1
            for j in range(r+1, n//2):
                group[2*j] = group[2*j+1] = rng.randrange(r+3)
            extra = []
            for a,b in combinations(range(n),2):
                if a in Z or b in Z or group[a] == group[b]:
                    if rng.random() < 0.53:
                        extra.append((a,b))
                        if rng.random() < 0.1:
                            extra.append((a,b))
            test(n, extra, [rng.randrange(-8,9) for _ in range(n//2+len(extra))],
                 rng.choice([2,3,7,15,83]),tot)
    print("forced-edge sample", dict(tot))

