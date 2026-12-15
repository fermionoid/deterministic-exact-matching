"""Verification by edge enumeration plus constructed, high-dimension branches."""
from collections import Counter
from itertools import combinations, product
from random import Random

from check_dyadic_joins import all_values
from odd_joins import solve, packing, unit_probability, good_base, change, split_basis
from dyadic_joins import bits, combine, graph_space, words


def score(edges, x):
    t = w = 0
    for i in bits(x):
        u, v, a = edges[i]
        t ^= (1 << u) ^ (1 << v)
        w += a
    return t, w


def verify(n, e, targets, moduli, stats):
    truth = all_values(e)
    stats['graphs'] += 1
    for target in targets:
        for q, p in moduli:
            residues = {w % q for w in truth[target]}
            for r in range(q):
                stats['calls'] += 1
                x = solve(n, e, target, r - 3*q, q, p, stats)
                assert (x is not None) == (r in residues), (n,e,target,r,q,x)
                if x is not None:
                    t, w = score(e,x)
                    assert x < (1 << len(e)) and t == target and w % q == r
                    stats['yes'] += 1


def check_pack(n, e, target, q, p, stats, exact=False):
    ends = [(u,v) for u,v,w in e]
    off, basis = graph_space(n,ends,target)
    costs, _ = combine(off,basis,tuple(w for u,v,w in e),0,q)
    units = sum(1 << i for i,w in enumerate(costs) if w % p)
    trans, _ = split_basis(basis,units)
    cycles = packing(n,ends,basis,units,len(trans),q)
    assert cycles is not None, (n,e,target,q,p)
    seen = 0
    for c in cycles:
        assert score(e,c)[0]==0 and not (seen & c) and c & units
        seen |= c
        prob = unit_probability(c & units,off,basis,costs,p)
        assert prob*4 >= 1
        if exact:
            count = sum(change(c,x,costs)%p!=0 for x in words(off,basis))
            assert count == prob*(1<<len(basis))
        stats['cycles'] += 1
    x = good_base(cycles,off,basis,units,costs,p)
    assert score(e,x)[0] == target
    for r in range(q):
        s = {}
        y = solve(n,e,target,r,q,p,s)
        t, w = score(e,y)
        assert t == target and w % q == r and s['pack']==1
        stats['high'] += 1


def main():
    stats = Counter()
    for n in range(1,5):
        pairs = list(combinations(range(n),2))
        for mult in product((None,-1,0,3),repeat=len(pairs)):
            e = [(u,v,w) for (u,v),w in zip(pairs,mult) if w is not None]
            verify(n,e,{0,(1<<n)-1},((3,3),(9,3)),stats)
    print('small', stats,flush=True)
    ran = Random(739822)
    for i in range(660):
        n = ran.randrange(1,9)
        e = [(ran.randrange(n),ran.randrange(n),ran.choice(
            (-3,0,-1,2,-(1<<139)+17,1<<107,ran.randrange(-25,26))))
             for _ in range(ran.randrange(14))]
        parity = score(e,ran.randrange(1<<len(e)))[0]
        verify(n,e,{0,parity,ran.randrange(1<<n)},
               ((1,3),(3,3),(5,5),(7,7),(9,3),(25,5),(27,3)),stats)
    print('total',stats,flush=True)
    for q,p in ((3,3),(5,5),(7,7),(9,3)):
        k = 4*(q-1)
        e = [(u,u,1+3*(i&1)) for i,u in enumerate(range(k))]
        if p == 3 or p > 4:
            check_pack(k,e,0,q,p,stats,exact=(q==3))
        # A shared closing edge controls whether each parallel pair has
        # a nonzero change. The pairs can have opposite preferences.
        e = [(u,u+1,(1 if i==0 or u%3 else -1)) for u in range(k) for i in range(2)]
        e.append((k,0,p))
        for target in (0,3):
            check_pack(k+1,e,target,q,p,stats,exact=(q==3))
    # Extra zero-weight edges may alter the admissible contour patterns.
    for i in range(4):
        k, q, p = 9, 3, 3
        e = [(i,(i+1)%k,ran.choice([0,p])) for i in range(k)]
        for u in range(k):
            e += [(u,(u+1)%k,ran.choice([-1,1])) for j in range(2)]
        check_pack(k,e,0,q,p,stats)
    print('pack',stats,flush=True)
    # Regression for the long outer circle in Ultra review 149. It has a
    # 63-dimensional projection but the short triangles already suffice.
    from unittest.mock import patch
    import odd_joins
    original = odd_joins.words
    def bounded(x,bs):
        assert len(bs) <= 12
        return original(x,bs)
    for extra in (0,1699):
        h = 31
        n = 3*h + 2*bool(extra)
        e = [(i+h*j,i+h*((j+1)%3),1) for i in range(h) for j in range(3)]
        e += [(j,(j+1)%(3*h),1) for j in range(3*h)]
        e += [(3*h,3*h+1,1)]*extra
        marks = {}
        with patch.object(odd_joins, 'words', bounded):
            x = solve(n,e,0,1,9,3,marks)
        assert marks['pack']==1 and score(e,x)[0]==0 and x.bit_count()%9==1
        print('outer',n,len(e),x.bit_count(),flush=True)
    q = 3**1101
    marks = {}
    assert solve(1<<70,[(0,0,q//3)],0,q//3,q,3,marks)==1
    assert solve(1<<70,[(0,0,q//3)],0,2*(q//3),q,3) is None
    assert solve(10,[(0,0,1)],8,0,9,3) is None
    assert marks['divide']==1100
    print('deep',marks,flush=True)


if __name__=='__main__':
    main()
