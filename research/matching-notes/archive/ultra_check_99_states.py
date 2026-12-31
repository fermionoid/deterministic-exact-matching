"""Exact check of every functional zero pattern, for h=2.
Use a sparse exterior product. Each exponent in a monomial of a <=4
column minor is <=4, so packing digits in base 8 is injective.
"""
from itertools import combinations,product
from collections import Counter
from functools import lru_cache
from math import comb
stats=Counter()
def poly(d):
    return tuple(sorted((k,v) for k,v in d.items() if v))
def scale(x,c):
    return tuple((m,c*b) for m,b in x) if c else ()
def wedge(A,x):
    B=[Counter() for _ in range(16)]
    for I,a in enumerate(A):
        if not a:continue
        for j,b in enumerate(x):
            if I>>j&1:continue
            out=B[I|(1<<j)]
            sign=(-1)**((I>>(j+1)).bit_count())
            for M,u in a:
                for N,v in b: out[M+N]+=u*v*sign
    return tuple(poly(c) for c in B)

def process(n,d,k,E):
    assert d*(k+1)==2
    states=[(v,j) for v in reversed(range(n)) for j in range(k+1)]
    roots=set((v,j) for v,j in states if v>=n-d)
    parents={u:[] for u in states}
    for id0,(v,w,c) in enumerate(E):
        for j in range(k+1-c):
            parents[v,j].append(((w,j+c),8**id0))
    Q={}
    for v,j in states:
        if (v,j) in roots:
            col=tuple(((0,1),) if a==j*d+v-(n-d) else () for a in range(2))
        else:
            out=[Counter(),Counter()]
            for u,ex in parents[v,j]:
                for a,q in enumerate(Q[u]):
                    for m,b in q:out[a][m+ex]+=b
            col=tuple(poly(x) for x in out)
        Q[v,j]=col
    # Four distinct nonzero directions plus a duplicate and zero.
    P=((1,0),(0,1),(1,1),(1,-1),(2,0),(0,0))
    T={(u,i):tuple(scale(q,c) for c in p for q in Q[u])
       for u in states for i,p in enumerate(P)}
    allcols=list(dict.fromkeys(T.values()))
    nums={v:j for j,v in enumerate(allcols)}
    patterns=set()
    def analyze(inside,rank):
        if inside in patterns:return
        patterns.add(inside)
        A={u:{i for i in range(len(P)) if nums[T[u,i]] not in inside} for u in states}
        exc=set()
        for u in states:
            if u in roots:continue
            uni=set().union(*(A[w] for w,e in parents[u]))
            assert A[u]<=uni
            if uni!=A[u]:exc.add(u)
        phys={v for v,j in exc}
        assert len(phys)<=rank and len(exc)<=(k+1)*4
        if len(phys)<len(exc):stats["multi-layer"]+=1
        stats["largest exceptions"]=max(stats["largest exceptions"],len(exc))
        generators=[A[u] for u in roots|exc]
        for u in states:
            assert A[u]==set().union(*(B for B in generators if B<=A[u]))
        for i in range(len(P)):
            reach=set()
            for u in states:
                if u in roots:
                    if i in A[u]:reach.add(u)
                elif not (u in exc and i not in A[u]) and any(w in reach for w,_ in parents[u]):
                    reach.add(u)
            assert reach=={u for u in states if i in A[u]}
            stats["reach checks"]+=1
        stats["patterns"]+=1
    # Every nonzero functional's zero columns span dimension <=3.
    # Conversely the closure of each independent <=3-set can be realized
    # as the exact zero set over an infinite field.
    def recurse(A,rank,first):
        inside=set()
        nextA=[]
        for j,x in enumerate(allcols):
            W=wedge(A,x)
            if not any(W):inside.add(j)
            elif j>=first and rank<3:nextA.append((W,j+1))
        analyze(frozenset(inside),rank)
        for W,j in nextA:recurse(W,rank+1,j)
    recurse((((0,1),),)+((),)*15,0,0)
    print("states, edges, tensor columns, zero patterns",len(states),len(E),len(allcols),len(patterns))

if __name__=="__main__":
    process(5,1,1,[(0,1,0),(1,2,0),(1,3,0),(2,4,0),(2,4,1),(3,4,0),(0,4,1)])
    process(6,2,0,[(0,1,0),(0,2,0),(1,3,0),(2,4,0),(2,5,0),(3,4,0),(3,5,0)])
    print(stats)

