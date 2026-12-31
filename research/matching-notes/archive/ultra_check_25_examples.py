"""Independent exact checks of the examples and of the neighbouring one-edge claims."""
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb


def matchings(n,E,removed=()):
    @lru_cache(None)
    def rec(U):
        if not U:return ((),)
        i=min(U)
        return tuple((k,)+p for k,(u,v) in enumerate(E)
                     if i in (u,v) and u in U and v in U for p in rec(U-{u,v}))
    return rec(frozenset(range(n))-set(removed))


def rank(n,E,p):
    B=[[0]*n for _ in range(n)]
    for x,y in E:
        a,b=sorted((x,y))
        B[a][b]+=1;B[b][a]-=1
    k=0
    for j in range(n):
        a=next((r for r in range(k,n) if B[r][j]%p),None)
        if a is None:continue
        B[k],B[a]=B[a],B[k]
        u=pow(B[k][j],-1,p)
        for r in range(k+1,n):
            d=B[r][j]*u%p
            B[r]=[(x-d*y)%p for x,y in zip(B[r],B[k])]
        k+=1
    return k


def audit_triangles(t,edges,marked):
    E=[(3*i+j,3*i+(j+1)%3) for i in range(t) for j in range(3)]+edges
    assert len({tuple(sorted(e)) for e in E})==len(E)
    blocks=Counter(tuple(sorted((u//3,v//3))) for u,v in edges)
    assert len(blocks)==comb(t,2) and min(blocks.values())==1
    assert sorted(blocks.values())==([1,2,2,2,4,4] if t==4 else [1]*15)
    pm=matchings(t*3,E)
    assert set().union(*[set(m) for m in pm])==set(range(len(E)))
    red={E.index(pair) for pair in marked}
    removed=sorted(v for pair in marked for v in pair)
    sub=matchings(t*3,E,removed)
    assert len(sub)==1
    counts=Counter(len(set(m)&red) for m in pm)
    assert counts[len(marked)]==1
    print('triangles',t,'n,m',3*t,len(E),'pair counts',sorted(blocks.items()))
    print('PM histogram',sorted(counts.items()),'all edges covered','red ids',sorted(red))
    print('deletions',removed,'unique residual PM',sorted(sub[0]),[E[k] for k in sorted(sub[0])])
    print('rank lower',3*t-len(removed),'claimed hypothetical upper',2*t)
    assert 3*t-len(removed)>2*t


def counterexamples():
    # Exactly one deficient pair. In the 10-vertex case only the U restriction fails.
    short=[(2,3),(3,4),(4,2),(5,6),(6,7),(7,5),(0,1),(0,2),(0,3),
           (0,5),(0,6),(1,2),(1,3),(1,5),(1,6),(2,5),(4,5),(2,7)]
    for extra in [[],[(0,8),(8,9),(8,1),(9,2)]]:
        E=short+extra
        n=10 if extra else 8
        blocks=[{0,8,9} if extra else {0},{1},{2,3,4},{5,6,7}]
        U=[{v for v in B if matchings(n,E,(set(range(n))-B)|{v})} for B in blocks]
        def between(X,Y):
            return sum((u in X and v in Y) or (u in Y and v in X) for u,v in E)
        raw=[between(X,Y) for X,Y in combinations(blocks,2)]
        usable=[between(X,Y) for X,Y in combinations(U,2)]
        assert usable[0]==1 and min(usable[1:])==2
        assert raw[0]==1+int(bool(extra)) and raw[1:]==usable[1:]
        pm=matchings(n,E)
        assert set().union(*map(set,pm))==set(range(len(E)))
        sub=matchings(n,E,[2,5])
        assert len(sub)==1 and sum(15 in m for m in pm)==1
        print('n, raw, usable, #PM, residual',n,raw,usable,len(pm),sorted(sub[0]))
    # A,B,C,D. Deleted vertices C0,D0.
    audit_triangles(4,[(0,3),(0,7),(0,8),(1,6),(2,6),(1,9),(2,9),
                       (4,6),(5,6),(3,10),(3,11),(4,9),(5,9),(6,9),(6,10)],[(6,9)])
    # A,B,C,D,E,F. Deleted vertices C0,D0,E0,F0.
    audit_triangles(6,[(0,3),(0,7),(0,10),(1,12),(2,15),
                       (4,6),(5,9),(3,13),(3,16),(8,11),
                       (6,12),(6,15),(9,12),(9,15),(14,17)],[(6,12),(9,15)])
    # Smaller matching-covered example with P3 blocks.
    path=[(3*i+k,3*i+k+1) for i in range(4) for k in [0,1]]
    links=[(3*i+2*int(j==(i+1)%4),3*j+2*int(i==(j+1)%4))
           for i,j in combinations(range(4),2)]
    E=path+links
    pm=matchings(12,E)
    assert len(pm)==3 and set(range(14))==set().union(*map(set,pm))
    print('P3 blocks',links,pm)
    # Petersen, mismatch between characteristic 2 and 3.
    E=[(i,(i+1)%5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]
    E.extend((i,i+5) for i in range(5))
    pm=matchings(10,E)
    assert rank(10,E,2)==6
    values=[(sum(e>=10 for e in m)-1)%3 for m in pm]
    print('Petersen rank mod 2, mod 3',rank(10,E,2),rank(10,E,3),'PMs',pm,'f mod 3',values)
    assert sorted(values)==[0,0,0,0,0,1]
    red=[sum(e>=10 for e in m) for m in pm]
    assert Counter((i+j)%3 for i in red for j in red)=={0:10,1:1,2:25}
    # Same graph K4, two partitions with different conclusions.
    E=list(combinations(range(4),2))
    assert rank(4,E,2)==4 and len(matchings(4,E))==3


def manuscript():
    E=[(i,i+1) for i in range(7)]+[(0,7),(1,4),(2,5),(3,6)]
    M={7,8,9,10}
    pm=matchings(8,E)
    assert rank(8,E,2)==4 and len(pm)==6
    lengths=[]
    for z in pm:
        D=set(z)^M
        if not D:continue
        reached=set(E[min(D)])
        for _ in range(8):
            for e in D:
                if reached.intersection(E[e]):reached.update(E[e])
        assert len(reached)==len(D)
        lengths.append(len(D))
    assert lengths==[8,6,6,4,4]
    print('eight vertices PMs',pm,'cycle lengths',lengths)
    for p in [2,3,5,7,11,13,17,19]:
        for D in range(35):
            for t in range(D+1):
                d=max(j for j in range(t,D+1) if comb(j,t)%p)
                for u in range(D+1):
                    assert sum((-1)**(j-t)*comb(j,t)*comb(u,j) for j in range(t,d+1))%p==int(u==t)
                if D==2*p-2 and t==p-1:assert d==p-1
    print('binomial formulas confirmed for 8 primes and D=0..34')


if __name__=='__main__':
    manuscript()
    counterexamples()
