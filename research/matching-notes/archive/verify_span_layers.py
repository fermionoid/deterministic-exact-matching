"""Checks for Section 45, including witnesses and the non-enumerative boxes."""
from itertools import product,combinations
from collections import Counter
from random import Random
from math import gcd

from rank_cut import matching
from span_layers import spectrum,normalize,_anchor_boxes
from verify_mod_four import truth


def run(n,E,counts):
    expected = truth(n,E)
    found = spectrum(n,E)
    assert set(found)==expected,(n,E,expected,found)
    for w,M in found.items():
        assert [E[e][0] for e in M]==list(range(n))
        assert sorted(E[e][1] for e in M)==list(range(n))
        assert sum(E[e][2] for e in M)==w
    counts['graphs'] += 1
    counts['witnesses'] += len(found)
    if len(found)>1:
        A,lo,g,c,p,q = normalize(n,E)
        assert g==gcd(*(w-lo for w in expected))
        k = sum(p)-sum(q)
        assert k==(max(expected)-min(expected))//g
        counts['holes'] += int(k+1!=len(found))
        counts['multilevel'] += int(max(p)>1)
        counts['gcd>1'] += int(g>1)


def anchors(rng,counts):
    for n in range(3,7):
        for _ in range(5):
            d = 3
            L,R = set(range(n)),set(range(n-d))
            I = [(u,v,u*n+v) for u in L for v in R
                 if u==v or rng.random()<0.6]
            M = matching(L,R,I)
            need = {frozenset(T) for T in combinations(range(n),d)
                    if matching(L-set(T),R,I) is not None}
            got = set()
            for F in _anchor_boxes(L,R,I,M,d):
                got.update(frozenset(T) for T in product(*F))
                if got==need:
                    break
            assert got==need
            counts['anchor covers'] += 1


def main():
    rng = Random(45045)
    counts = Counter()
    run(0,[],counts)
    for n,c in ((2,4),(3,2)):
        for a in product(range(-1,c),repeat=n*n):
            E = [(i//n,i%n,w) for i,w in enumerate(a) if w>=0]
            run(n,E,counts)
    for n in range(3,9):
        for _ in range(150):
            g = rng.choice([1,2,100003,7**32])
            u = [rng.randrange(-12,13) for _ in range(n)]
            v = [rng.randrange(-12,13) for _ in range(n)]
            E = [(i,j,g*rng.randrange(-2,4)+u[i]+v[j])
                 for i in range(n) for j in range(n)
                 if rng.random()<.3 or (i==j and rng.random()<.7)]
            if E:
                i,j,w = rng.choice(E)
                E.append((i,j,w+g*rng.randrange(1,4)))
            run(n,E,counts)
    anchors(rng,counts)
    # Three disjoint alternating cycles 1,2,8 as in Section 41.2.
    E = [(i,i,0) for i in range(12)]
    for first,length,red in [(0,2,1),(2,2,2),(4,8,8)]:
        E.extend((first+i,first+(i+1)%length,int(i<red)) for i in range(length))
    assert set(spectrum(12,E))=={0,1,2,3,8,9,10,11}
    # Two very long red/blue alternating cycles with a common large gcd.
    n = 75
    E = [(i,i,0) for i in range(n)]
    for s,l in ((0,30),(30,45)):
        E += [(s+i,s+(i+1)%l,1) for i in range(l)]
    assert set(spectrum(n,E))=={0,30,45,75}
    print(counts,'extra cycles passed')


if __name__=='__main__':
    main()
