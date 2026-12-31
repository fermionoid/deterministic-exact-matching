"""Sections 46, 50. Brute-force spectra, witnesses, ordinary matching, resets."""
from collections import Counter
from itertools import combinations,product
from random import Random
from sys import argv

from general_span import _perfect,layer_score,prepare,spectrum,spread_heights


def truth(n,E):
    adj = [[] for _ in range(n)]
    for i,j,w in E:
        if i!=j:
            adj[min(i,j)].append((max(i,j),w))
    def visit(U,value):
        if not U:
            yield value
            return
        i = min(U)
        for j,w in adj[i]:
            if j in U:
                yield from visit(U-{i,j},value+w)
    return set(visit(set(range(n)),0))


def check(n,E,stats):
    info = {}
    actual = spectrum(n,E,stats=info)
    stats['merged instances'] += int(info['merged']>0)
    target = truth(n,E)
    assert set(actual)==target,(n,E,target,actual)
    for w,M in actual.items():
        assert len(M)*2==n and sorted(i for e in M for i in E[e][:2])==list(range(n))
        assert sum(E[e][2] for e in M)==w
        stats['witnesses'] += 1
    stats['spectra'] += 1
    if n<=4 or n>=6 and stats['spectra']%31==0:
        for k in (-1,0,1,2,3):
            other = spectrum(n,E,reset_width=k,spread=False)
            assert set(other)==target,(n,E,k,other,target)
            for w,M in other.items():
                assert sorted(i for e in M for i in E[e][:2])==list(range(n))
                assert sum(E[e][2] for e in M)==w
            stats['branch comparisons'] += 1
    if target:
        stats['feasible'] += 1
        A,a,g,C,h = prepare(n,E)
        if g:
            assert all((2*w-a)%g==0 and 0<=2*w-a<=g*sum(h) for w in target)
            stats['negative h'] += int(min(h)<0)
            stats['multiple layers'] += int(max(h)>1)
            stats['cover gap'] += int(a<2*min(target) or a+g*sum(h)>2*max(target))


def wheel(t):
    # Replace every rim vertex with a triangle.
    h = 3*t
    E = []
    for j in range(t):
        a,b,c = 3*j,3*j+1,3*j+2
        E += [(a,b,0),(a,c,0),(b,c,1),(h,a,0),(c,(b+3)%h,0)]
    return h+1,E


def main():
    stats = Counter()
    for n in (0,2,4):
        pairs = list(combinations(range(n),2))
        for labels in product((-1,0,1),repeat=len(pairs)):
            check(n,[(i,j,c) for (i,j),c in zip(pairs,labels) if c>=0],stats)
    rng = Random(460046)
    for n in range(1,13):
        for _ in range(60):
            E = [(u,v,rng.randrange(2)) for u,v in combinations(range(n),2)
                 if rng.random()<.4]
            if E:
                i,j,w = rng.choice(E)
                E += [(j,i,1-w),(i,i,1)]
            check(n,E,stats)
    for n in (4,6,8):
        for _ in range(80):
            weights = [rng.randrange(-3,4) for j in range(n)]
            E = [(i,j,(2**60+1)*rng.randrange(-1,2)+weights[i]+weights[j])
                 for i,j in combinations(range(n),2) if rng.random()<.51]
            check(n,E,stats)
    for t in (3,5,7,9,11,15):
        n,E = wheel(t)
        A,a,g,C,h = prepare(n,E)
        assert (a,g,sum(h))==(0,1,t+1)
        assert len(C)==len(E)
        edges = [(x,y,i) for i,(x,y,_) in enumerate(E)]
        for x,y in combinations(range(n),2):
            assert _perfect(set(range(n))-{x,y},edges) is not None
            stats['wheel pair deletions'] += 1
        if t<=7:
            assert set(spectrum(n,E))=={0,1}
    for k in (3,4,5,10,20,30):
        E = ([(i,k+i,0) for i in range(k)]+
             [(i,k+(i+1)%k,1) for i in range(k)]+
             [(i,k,1) for i in range(k-1)])
        _,a,g,C,h = prepare(2*k,E)
        assert a==0 and g==1 and sum(h)==2*k
        assert layer_score(spread_heights(E,C,h))==(0,1,2*k)
        info = {}
        assert set(spectrum(2*k,E,stats=info))==set(range(k+1))
        assert info['merged']>0 and info['block']==0
        stats['layer families'] += 1
    for mask in range(1<<15):
        G = [(x,y,e) for e,(x,y) in enumerate(combinations(range(6),2))
             if (mask>>e)&1]
        got = _perfect(set(range(6)),G)
        assert bool(truth(6,G))==(got is not None)
        if got:
            assert len(got)==3
            assert {v for x,y,e in G if e in got for v in (x,y)}==set(range(6))
        stats['ordinary'] += 1
        if '--full' in argv:
            check(6,[(x,y,rng.randrange(2)) for x,y,e in G],stats)
    print(stats)


if __name__=='__main__':
    main()
