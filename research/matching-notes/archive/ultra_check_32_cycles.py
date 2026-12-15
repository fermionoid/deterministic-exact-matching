"""Enumerate perfect matchings, lift Q as a multiset, and audit two-hole components."""
from functools import lru_cache
from collections import Counter
from itertools import combinations
from random import Random

def ring(n,high,chords):
    X=[(2*i,2*i+1,0,0) for i in range(n)]
    Y=[(2*i+1,(2*i+2)%(2*n),high if i==0 else (2 if i==2 and high==3 else 0),int(i==0)) for i in range(n)]
    return X+Y+chords

def example(which):
    if which=='D':
        return 5,ring(5,3,[(1,9,0,0),(2,4,0,0),(5,8,1,1),(0,3,5,0)])
    if which=='Dpair':
        return 4,ring(4,3,[(1,7,0,0),(2,4,0,0),(5,6,1,1),(0,3,5,0)])
    if which=='E':
        return 4,ring(4,6,[(1,5,1,1),(2,4,1,0),(1,7,3,0),(4,6,1,1),
                           (0,3,10,0),(0,5,11,0)])
    if which=='Eplus':
        n,E=example('E')
        E[11]=(3,6,1,1)
        E[13]=(0,5,17,0)
        return n,E
    raise ValueError(which)

def allsets(N,E):
    @lru_cache(None)
    def enum(V):
        if not V:return (frozenset(),)
        u=min(V)
        R=[]
        for i,(a,b,*_) in enumerate(E):
            if u in (a,b) and a in V and b in V:
                R.extend(M|{i} for M in enum(V-{a,b}))
        return tuple(R)
    return lambda holes:enum(frozenset(range(N))-holes)

def cp(E,M):
    return sum(E[i][2] for i in M),sum(E[i][3] for i in M)%2

def key(E,M):
    return cp(E,M)[0],sum(1<<i for i in M)

def decompose(E,ids):
    # Occurrences of one edge at distinct positions are separate.
    D={}
    for j,i in enumerate(ids):
        for x in E[i][:2]:D.setdefault(x,[]).append(j)
    assert all(len(row)==2 for row in D.values())
    unused=set(range(len(ids)))
    cycles=[]
    while unused:
        j=min(unused)
        start=E[ids[j]][0]
        v=start
        V=[];edges=[]
        while True:
            V.append(v)
            j=next(j for j in D[v] if j in unused)
            unused.remove(j)
            i=ids[j]
            edges.append(i)
            v=sum(E[i][:2])-v
            if v==start:break
        assert len(V)==len(set(V))
        cycles.append((V,edges,cp(E,edges)[1]))
    return cycles

def analyze(n,E,show=False,N=None,common=()):
    if N is None:N=2*n
    X=frozenset(range(n))|set(common)
    Y=frozenset(range(n,2*n))|set(common)
    enum=allsets(N,E)
    p=lambda M:cp(E,M)[1]
    cost=lambda M:key(E,M)
    perfect=sorted(enum(set()),key=cost)
    assert perfect[0]==X and next(M for M in perfect if p(M)!=p(X))==Y
    if show:
        assert set().union(*perfect)==set(range(len(E)))
        assert len({cp(E,M)[0] for M in perfect})==len(perfect)
        print('edges',list(enumerate(E)))
        print('PMs',[(sorted(M),cp(E,M)) for M in perfect])
    data={}
    for length in range(1,n+1):
        for i in range(n):
            j=(i+length-1)%n
            holes={2*i,2*j+1}
            P=X-{(i+r)%n for r in range(length)}|{n+(i+r)%n for r in range(length-1)}
            Q=list((Counter(X)+Counter(Y)-Counter(P)).elements())
            assert len(Q)==N//2+1
            choices=sorted(enum(holes),key=cost)
            assert P in choices
            better=[M for M in choices if p(M)==p(P) and cost(M)<cost(P)]
            bad=[]
            for M in better:
                ids=Q+sorted(M)
                cycles=decompose(E,ids)
                assert sum(len(V)%2 for V,_,_ in cycles)==2
                assert all(len(V)%2==len(holes&set(V)) for V,_,_ in cycles)
                u,v=[next(t for V,_,t in cycles if a in V) for a in (2*i,2*j+1)]
                q=sum(t for V,_,t in cycles if len(V)%2==0)%2
                assert u^v^q==1
                bad.append((M,(u,v,q),cycles))
            data[i,length]=P,choices,bad
            if show and i==0 and (length==2 or length==3):
                print('I',i,j,'P',sorted(P),cp(E,P),'Q',Q)
                print('hole matchings',[(sorted(M),cp(E,M)) for M in choices])
                print('cheaper same label',bad)
    return data

def cases():
    for which in ['D','Dpair','E','Eplus']:
        n,E=example(which)
        data=analyze(n,E,True)
        for length in ([2,3] if which.startswith('E') else [2]):
            P,choices,bad=data[0,length]
            assert len(bad)==1
            M,(u,v,q),C=bad[0]
            assert cp(E,M)[0]<cp(E,P)[0]
            assert M==choices[0] and cp(E,M)[0]<cp(E,choices[1])[0]
            if which.startswith('E'):
                assert (u,v,q)==((1,0,0) if length==2 else (0,1,0))
            else:assert (u,v,q)==(0,0,1)
        if which.startswith('E'):
            assert all(bad[0][1][-1]==0 for _,_,bad in data.values() if bad)
        if which=='Eplus':
            assert all(len(data[0,l][2][0][2])==2 for l in (2,3))
            assert data[0,2][2][0][0]^data[0,3][2][0][0]=={8,10,3,11}
        print('bad intervals',[(k,v[2][0][1]) for k,v in data.items() if v[2]])

if __name__=='__main__':cases()
