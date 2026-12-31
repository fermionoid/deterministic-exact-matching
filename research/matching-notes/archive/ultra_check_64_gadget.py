"""Independent tests for true_gap, section 6. Exact integer arithmetic."""
from itertools import product, combinations
from random import Random
from collections import Counter
from functools import lru_cache


def ancestors(par):
    a = [frozenset({0})]
    for i, j in enumerate(par[1:], 1):
        a.append(a[j] | {i})
    return a


def layers(par, r, z, oldsum):
    d = len(par)
    g = list(r)
    q = [0]
    for t in range(1, d):
        j = par[t]
        g[j] -= r[t]
        q.append(q[j] + (1 - 2 * r[t]) * z[t])
    n = tuple(d + 3 + max(0, x) for x in g)
    m = tuple(d + 3 + max(0, -x) for x in g)
    bias = oldsum - sum(x * y for x, y in zip(g, q))
    q = [v + bias for v in q]
    assert sum(n) - sum(m) == 1
    assert sum((x - y) * v for x, y, v in zip(n, m, q)) == oldsum
    graph = [[j] for j in range(d)]
    for t in range(1, d):
        j = par[t]
        if r[t]:
            graph[t].append(j)
        else:
            graph[j].append(t)
    a = ancestors(par)
    for t, out in enumerate(graph):
        for u in out:
            assert q[t] - q[u] + sum(z[i] for i in a[t] ^ a[u]) == 0
    return n, m, graph, q


def permanent(n, m, graph, port):
    # Remove one designated left vertex. Match remaining labeled left vertices
    # one by one. Right vertices in the same layer are interchangeable.
    d = len(n)
    rows = sorted((i for i in range(d) for _ in range(n[i] - (port == i))),
                  key=lambda i: len(graph[i]))
    assert len(rows) == sum(m)
    @lru_cache(None)
    def rec(k, cap):
        if k == len(rows):
            return { (0,) * (d - 1): 1 }
        a = rows[k]
        ans = Counter()
        for b in graph[a]:
            if not cap[b]:
                continue
            c = list(cap)
            c[b] -= 1
            for profile, cnt in rec(k+1, tuple(c)).items():
                if a != b:
                    v = list(profile)
                    v[max(a, b) - 1] += 1
                    profile = tuple(v)
                ans[profile] += cap[b] * cnt
        return ans
    return rec(0, m)


def all_small():
    runs = ways = cases = 0
    for d in range(1, 5):
        for par1 in product(*(range(i) for i in range(1, d))):
            par = (-1,) + par1
            a = ancestors(par)
            for r1 in product((0, 1), repeat=d-1):
                r = (1,) + r1
                z = [0] + [2**(i*3) + 1 for i in range(1,d)]
                n, m, graph, q = layers(par, r, z, -67)
                cases += 1
                for p in range(d):
                    tab = permanent(n, m, graph, p)
                    want = tuple(int((i in a[p]) != bool(r[i])) for i in range(1,d))
                    assert len(tab) == 1 and tab[want] > 0, (par, r, p, tab)
                    assert q[p] == -67 + sum(c * w for c,w in zip(want,z[1:]))
                    runs += 1
                    ways += tab[want]
    print("tree/parity", cases, "selected layers", runs, "fillings", ways)
    # Negative controls: reversing the sole tree edge eliminates every fill.
    for r, p in [((1,1),0), ((1,0),1)]:
        n, m, graph, _ = layers((-1,0), r, [0,1], 0)
        transposed = [[i for i in range(2) if j in graph[i]] for j in range(2)]
        assert not permanent(n, m, transposed, p)


def old_crossings():
    rng = Random(64006)
    stats = Counter()
    for case in range(180):
        # Distribute actual points over six odd bags, regroup independently
        # into a tree of odd sets with many nodes having no direct points.
        bags = []
        n = 0
        for _ in range(6):
            sz = rng.choice([1,3,5,7,9])
            bags.append(frozenset(range(n, n + sz)))
            n += sz
        pool = [frozenset({i}) for i in range(n)]
        family = [s for s in pool if rng.randrange(3) == 0]
        while len(pool) >= 4:
            rng.shuffle(pool)
            u = pool.pop() | pool.pop() | pool.pop()
            pool.append(u)
            family.append(u)
        fam = [frozenset(range(n))] + sorted(family, key=len, reverse=True)
        d = len(fam)
        par = [-1] + [max(j for j in range(i) if fam[i] < fam[j])
                      for i in range(1,d)]
        anc = ancestors(par)
        dep = [max(j for j, f in enumerate(fam) if x in f) for x in range(n)]
        z = [0] + [rng.randrange(1,100) for _ in family]
        s = max(sum(z[j] for j in anc[t]) for t in dep)
        for path in anc:
            assert sum(z[j] for j in path) <= s
        a = [rng.randrange(-300,301) for _ in range(n)]
        ext = []
        for b in bags:
            r = [len(b & f) % 2 for f in fam]
            la, rb, _, q = layers(par,r,z,sum(a[x] for x in b))
            ext.append((la, rb, q))
        for t in range(1,d):
            assert sum(l[i]+r[i] for l,r,_ in ext
                       for i in range(d) if t in anc[i]) % 2 == 1
        stats['empty_anchors'] += d - len(set(dep))
        def cut(i,j):
            return sum(z[t] for t in anc[dep[i]] ^ anc[dep[j]])
        def dual(i,j):
            return a[i] + a[j] + cut(i,j)
        def patch(b, x):
            v = sorted(b - {x})
            rng.shuffle(v)
            return sum(dual(i,j) for i,j in zip(v[::2],v[1::2]))
        for i,j in combinations(range(6),2):
            for x,y in product(sorted(bags[i]),sorted(bags[j])):
                left = ext[i][2][dep[x]] + ext[j][2][dep[y]] + cut(x,y)
                right = dual(x,y) + patch(bags[i],x) + patch(bags[j],y)
                assert left <= right
                stats['edge_packages'] += 1
                stats['strict'] += left < right
    print(dict(stats))
    assert stats['strict'] and stats['empty_anchors']


if __name__ == "__main__":
    all_small()
    old_crossings()
