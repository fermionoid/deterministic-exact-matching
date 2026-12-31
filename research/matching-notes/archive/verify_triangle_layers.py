"""Exhaustive primal checks and exact dual checks for triangle_layers."""
from collections import Counter
from itertools import combinations,product
from random import Random
from triangle_layers import triangle_dual,solve,choices
from verify_exposure import costs


def wheel(m,five=False):
    E = []
    p = 3*m
    n = 5*m-1
    for i in range(m):
        a,b,c = 3*i,3*i+1,3*i+2
        E.extend([(a,b,1),(b,c,0),(b,3*((i+1)%m),0),(c,p+2*i,0)])
        if five:
            E.extend([(a,n,0),(n,n+1,0),(n+1,c,0)])
            n += 2
        else:
            E.append((a,c,0))
    E.extend((v,v+1,0) for v in range(p,p+2*m-2))
    return n,E


def verify(n,E,stats,dual=None):
    local = Counter()
    truth = costs(frozenset(range(n)),E)
    ans = solve(n,E,local,dual)
    assert truth==set(ans),(n,E,truth,ans,local)
    stats['cases'] += 1
    stats['positive'] += int(bool(truth))
    stats['witnesses'] += len(ans)
    stats['positive z'] += int(bool(local['triangles']))
    stats['shared'] += int(bool(local['shared']))
    stats['branches'] += local['branches']
    if truth:
        assert 2*max(truth)<=local['budget']
        stats['strict gap'] += int(2*max(truth)<local['budget'])
    for k,M in ans.items():
        assert sum(E[e][2] for e in M)==k
        assert sorted(v for e in M for v in E[e][:2])==list(range(n))
    return local


def main():
    stats = Counter()
    rng = Random(95017)
    for n in (0,2,4):
        pairs = list(combinations(range(n),2))
        for state in product(range(3),repeat=len(pairs)):
            E = [(a,b,w-1) for (a,b),w in zip(pairs,state) if w]
            verify(n,E,stats)
    for n in (6,8):
        for _ in range(80):
            E = [(u,v,rng.randrange(2)) for u,v in combinations(range(n),2)
                 if rng.randrange(3)==0]
            E.extend((v,v+1,0) for v in range(0,n,2))
            E.extend([(0,0,3),(0,1,1),(0,1,0)])
            verify(n,E,stats)
    # Two tight triangles with a common vertex, and parallel alternatives.
    T = [(0,1,2),(0,3,4)]
    for _ in range(40):
        E = [(i,j,1) for A in T for i,j in combinations(A,2)]
        E.extend((i,j,0) for i,j in combinations(range(6),2) if rng.randrange(2))
        E.append((0,5,0))
        verify(6,E,stats,([0]*6,{A:2 for A in T}))
    # All-blue interior and genuinely negative prices in the open branch.
    E = [(i,j,0) for i,j in combinations(range(3),2)]+[(2,3,0)]
    verify(4,E,stats,([-1,-1,-1,1],{(0,1,2):2}))
    # Compact separator family, including the non-enumerative path.
    family = []
    for A in choices(301,2):
        family.append(A)
        if len(family)>=128:
            break
    for x,y in combinations(range(301),2):
        assert {(x in A,y in A) for A in family}==set(product((True,False),repeat=2))
    print(stats,flush=True)
    for m in (3,5):
        for flag in (False,True):
            n,E = wheel(m,flag)
            y,z = triangle_dual(n,E)
            assert sum(y)+sum(z.values())==(m+1 if flag else 2)
            print(m,flag,n,len(z),sum(y)+sum(z.values()),flush=True)
            if not flag:
                verify(n,E,stats,(y,z))
    print(stats,flush=True)


if __name__=='__main__':
    main()
