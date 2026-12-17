"""Interval optimization of interlacement trees with local incompatibilities.
D has positions 0,...,n-1. Each item is a,b,cost,label,resource_mask.
Use exact cost arithmetic. Return formal assignments, possibly with collisions.
"""
from functools import lru_cache
from collections import defaultdict

def solve(n,options):
    if n<2 or n%2:raise ValueError('even circle required')
    options=tuple(options)
    if not options:return {}
    active=set()
    for a,b,w,t,r in options:
        if not(0<=a<n and 0<=b<n and a!=b and t in (0,1) and r>=0):
            raise ValueError('bad item')
        active.update((a,b))
    # Delete pairs of unused consecutive vertices. This keeps exactly the
    # same cyclic order and parity relation on all possible endpoints.
    pos={}
    m=0
    for x in sorted(active):
        m+=(x-m)%2
        pos[x]=m
        m+=1
    n=m+m%2
    edges=defaultdict(list)
    colors=defaultdict(set)
    for i,(a,b,w,t,r) in enumerate(options):
        a,b=pos[a],pos[b]
        edges[a,b].append(i);edges[b,a].append(i)
        colors[a].add(r);colors[b].add(r)
    # Only the last two resource masks on either side are needed.
    def ok(A):
        return all(not (r&s) for r,s in zip(A,A[2:]))
    def keep(B,key,w,t):
        if key not in B or w<B[key][0]:B[key]=(w,t)
    W={}
    def stack(a,b,x,r):
        return W[a%n,b-a+1,x%n,r]
    @lru_cache(None)
    def bridge(a,b,c,d,par):
        # [a,b], [c,d] are disjoint odd intervals, par is None at closure.
        R={}
        for x in range(a,b+1):
            for y in range(c,d+1):
                for j in edges.get((x%n,y%n),()):
                    _,_,cost,label,rs=options[j]
                    A=stack(a,b,x,rs)
                    B=stack(c,d,y,rs)
                    for (L,t),(w,T) in A.items():
                        for (M,u),(v,U) in B.items():
                            V=L+(() if par is None else (par,))+M[::-1]
                            if ok(V):
                                keep(R,(rs,t^u^label),w+v+cost,T+U+(j,))
        return R
    def build(a,b,x,r):
        if a==b:return {((),0):(0,())}
        R={}
        for l,h in ((a+2,b),(a,b-2)):
            if l<=x<=h:
                for k,(w,T) in stack(l,h,x,r).items():keep(R,k,w,T)
        for l in range(a+1,x+1,2):
            for h in range(b-1,x-1,-2):
                A=stack(l,h,x,r)
                if not A:continue
                B=bridge(a,l-1,h+1,b,r)
                for (L,t),(w,T) in A.items():
                    for (s,u),(v,U) in B.items():
                        if len(L)==2 and L[0]&s:continue
                        keep(R,((L+(s,))[-2:],t^u),w+v,T+U)
        return R
    for length in range(1,n,2):
        for a in range(n):
            for x in range(a,a+length):
                for r in colors.get(x%n,()):
                    W[a,length,x%n,r]=build(a,a+length-1,x,r)
    out={}
    for a in range(n):
        for l in range(1,n,2):
            for (r,t),(w,T) in bridge(a,a+l-1,a+l,a+n-1,None).items():
                keep(out,t,w,T)
    W.clear();bridge.cache_clear()
    return out
