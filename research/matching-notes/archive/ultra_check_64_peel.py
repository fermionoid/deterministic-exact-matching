"""Brute force old optimum, all critical levels and dual on original edges."""
from itertools import combinations, product
from random import Random
from collections import Counter


def matchings(v, ends, allowed):
    if not v:
        yield frozenset()
        return
    x = min(v)
    yield from matchings(v - {x}, ends, allowed)
    for e in sorted(allowed):
        if x in ends[e] and ends[e] <= v:
            for tail in matchings(v - ends[e], ends, allowed):
                yield tail | {e}


def components(v, ends, allowed):
    while v:
        p = frozenset({min(v)})
        while True:
            u = p.union(*(ends[e] for e in allowed if p & ends[e]))
            if u == p:
                break
            p = u
        yield p
        v = v - p


def check(n, ends, c, rng, counts):
    v = frozenset(range(n))
    edges = frozenset(range(len(c)))
    m = list(matchings(v, ends, edges))
    pm = [q for q in m if 2 * len(q) == n]
    if not pm:
        return
    counts['instances'] += 1
    big = 2*n*(1+max(map(abs,c))) + 1
    ell = [big-x for x in c]
    y = [0]*n
    free = [v.difference(*(ends[e] for e in q)) for q in m]
    def optimum(w):
        tab = [sum(w[e] for e in q) for q in m]
        val = max(tab)
        return tab, val, {i for i,x in enumerate(tab) if x == val}
    tab, val, top = optimum(ell)
    q0 = [m[i] for i in top]
    assert all(2*len(q)==n for q in q0)
    initial = val
    while True:
        mandatory = v.difference(*(free[i] for i in top))
        if not mandatory:
            break
        a = rng.choice(sorted(mandatory))
        h = val - max(b for b,f in zip(tab,free) if a in f)
        assert h>0 and y[a]==0
        y[a]=h
        ell=[x - h*(a in ends[e]) for e,x in enumerate(ell)]
        tab, val, new = optimum(ell)
        assert top < new and any(a in free[i] for i in new)
        top=new
    assert sum(y) <= initial
    z=Counter()
    prev=0
    for level in sorted({t for t in ell if t>0}):
        active = frozenset(e for e in edges if ell[e]>=level)
        cc = list(components(v,ends,active))
        for u in cc:
            assert len(u)%2
            if len(u)>1:
                z[u] += level-prev
        # Check both sides of a plateau without integer-length scans.
        inside = {u: {e for e in active if ends[e]<=u} for u in cc}
        for j in sorted({prev+1,level}):
            _, _, now = optimum([w-j+1 for w in ell])
            current = {m[i] & active for i in now}
            assert not v.difference(*(free[i] for i in now))
            assert all((q & active) in current for q in q0)
            for q in current:
                assert all(len(q & inside[u])*2+1==len(u) for u in cc)
        prev=level
    assert all(u.isdisjoint(t) or u<=t or t<=u for u,t in combinations(z,2))
    # Work with twice the original dual.
    a=[big-2*y[i]-sum(h for u,h in z.items() if i in u) for i in range(n)]
    for e in edges:
        assert sum(a[i] for i in ends[e])+sum(h for u,h in z.items()
                        if len(u & ends[e])==1) <= 2*c[e]
    assert sum(a)+sum(z.values()) == 2*min(sum(c[e] for e in q) for q in pm)
    counts['positive_sets'] += len(z)
    counts['nontrivial_nested'] += any(u<t for u,t in product(z,repeat=2))
    counts['parallel'] += len(set(ends))<len(ends)
    counts['max_bits'] = max(counts['max_bits'],prev.bit_length())


def main():
    rng=Random(64002)
    counts=Counter()
    base=list(map(frozenset,combinations(range(4),2)))
    for choice in product((None,-1,0,1,2),repeat=6):
        check(4,[e for e,x in zip(base,choice) if x is not None],
              [x for x in choice if x is not None],rng,counts)
    print("n=4",dict(counts))
    counts=Counter()
    for i in range(700):
        n=rng.choice([4,6,8,10])
        ends=[frozenset({j,j+1}) for j in range(0,n,2)]
        ends.extend(frozenset(rng.sample(range(n),2)) for _ in range(n+2))
        c=[rng.choice([-1,1])*(rng.randrange(6) + (1<<rng.randrange(10,220)
                                                 if i%4==0 else 0)) for e in ends]
        check(n,ends,c,rng,counts)
    print("multigraphs",dict(counts))
    assert counts['nontrivial_nested'] and counts['max_bits']>190


if __name__ == "__main__":
    main()
