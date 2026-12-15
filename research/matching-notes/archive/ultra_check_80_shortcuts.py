"""Exhaust all labeled simple graphs up to five vertices and sample larger graphs.
For each M, each T and each minimizer, examine all cuts and all neighbor classes.
"""
from itertools import combinations
from collections import defaultdict,Counter
from random import Random
from functools import lru_cache
from time import monotonic

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def undir(i,j):
    return (min(i,j),max(i,j))

def classes(n,E):
    allv=(1<<n)-1
    adj=[0]*n
    for u,v in E:
        adj[u]|=1<<v
        adj[v]|=1<<u
    for S in range(1,allv):
        groups=defaultdict(int)
        for u in bits(S):
            groups[adj[u]&~S] |= 1<<u
        for J,I in groups.items():
            if J:yield I,J

def matchings(n,E):
    table=defaultdict(list)
    def visit(start,used,chosen):
        table[used].append(frozenset(chosen))
        for k in range(start,len(E)):
            i,j=E[k]; mask=(1<<i)|(1<<j)
            if not mask&used:
                visit(k+1,used|mask,chosen+[E[k]])
    visit(0,0,[])
    return table

def paths(M,N):
    adj=defaultdict(set)
    for i,j in M^N:
        adj[i].add(j);adj[j].add(i)
    seen=set()
    for i in adj:
        if len(adj[i])==1 and i not in seen:
            x=i
            p=[i]
            seen.add(x)
            while adj[x]-seen:
                x=next(iter(adj[x]-seen))
                seen.add(x)
                p.append(x)
            yield p
    assert seen==set(adj)

def inspect(n,E,stat,limit=3):
    allv=(1<<n)-1
    tab=matchings(n,E)
    mx=max(u.bit_count() for u in tab)
    covers=[M for u,opts in tab.items() if u.bit_count()==mx for M in opts]
    groups=list(set(classes(n,E)))
    stat['graphs']+=1
    for M in covers[:limit]:
        for u,opts in tab.items():
            T=allv^u
            # Restrict to even-order problems. Smallest eligible k.
            k=max((n-mx+1)//2,(T.bit_count()+1)//2)
            opt=min(len(M^N) for N in opts)
            for N in opts:
                if len(M^N)!=opt:continue
                stat['optimal']+=1
                P=list(paths(M,N))
                assert len(P)<=2*k
                for I,J in groups:
                    a=b=0
                    for p in P:
                        mplus=mminus=nplus=nminus=0
                        for x,y in zip(p,p[1:]):
                            if ((I>>x)&1) and ((J>>y)&1):
                                if undir(x,y) in M:mplus+=1
                                else:nplus+=1
                            if ((J>>x)&1) and ((I>>y)&1):
                                if undir(x,y) in M:mminus+=1
                                else:nminus+=1
                        assert max(mplus,mminus)<=2 and max(nplus,nminus)<=1
                        a+=mplus+mminus
                        b+=nplus+nminus
                        stat['path M']=max(stat['path M'],mplus+mminus)
                        stat['path N']=max(stat['path N'],nplus+nminus)
                    assert a<=8*k and b<=4*k
                    stat['cut types']+=1

def tight():
    n=8
    E=[(i,j) for i in range(4) for j in range(4,8)]+[(5,6)]
    M=frozenset([(0,4),(1,5),(2,6),(3,7)])
    N=frozenset([(1,4),(5,6),(2,7)])
    opts=matchings(n,E)[255^9]
    assert N in opts and len(opts)==2 and all(not (S&M) for S in opts)
    print('tight path',list(paths(M,N)), 'completions',len(opts))
    # Without minimality a single alternating path may cross arbitrarily often.
    for h in range(3,11):
        M=frozenset((i,h+i) for i in range(h))
        N=frozenset((i+1,h+i) for i in range(h-1))
        assert len(list(paths(M,N)))==1 and len(M^N)==2*h-1
        best=(M-{(0,h),(h-1,2*h-1)})|{(h-1,h)}
        assert len(M^best)==3
    print('unrestricted K(h,h) nonminimal family checked')

if __name__=='__main__':
    tight()
    S=Counter()
    for n in range(1,6):
        A=list(combinations(range(n),2))
        for mask in range(1<<len(A)):
            inspect(n,[A[i] for i in bits(mask)],S,100)
    rng=Random(8001)
    for n in [6,7,8]:
        for _ in range(12):
            E=[e for e in combinations(range(n),2) if rng.random()<.33]
            inspect(n,E,S,2)
    print(dict(S))
