"""Exact narrow steps, with and without key deduplication."""
from itertools import combinations
from collections import deque
from functools import lru_cache

def layer(C,d):
    n=len(C)
    def evaluate(S):
        p=[i for i,v in enumerate(C) if v not in S]
        bad=[(i,j) for i,j in zip(p,p[1:]+[p[0]+n]) if (j-i)%2==0]
        if len(bad)!=1:return None
        i,j=bad[0]
        return (tuple(sorted([C[i],C[j%n]])),tuple(C[t%n] for t in range(i+1,j,2)))
    return {R:v for R in combinations(range(n),2*d-1) if (v:=evaluate(set(R)))}
@lru_cache(None)
def natural(n,d):return layer(tuple(range(n)),d)
def graph(B,d):
    A=natural(len(B),d)
    V=layer(B,d)
    keys={R:(A[R][0],V[R][0]) for R in V if R in A}
    F={R for R,(u,v) in keys.items() if set(u)&set(v)}
    arcs={R:[] for R in keys}
    for R in keys:
        if R in F:continue
        for X,Y in [(A,V),(V,A)]:
            for i in X[R][0]:
                for j in Y[R][1]:
                    T=tuple(sorted((set(R)|{i})-{j}))
                    assert T in keys
                    arcs[R].append(T)
    return keys,F,arcs
def kernel(keys,F,arcs):
    U=set(keys)-F
    while True:
        K={keys[R] for R in U}
        T={R for R in U if all(keys[J] in K for J in arcs[R])}
        if T==U:return U
        U=T
def bfs(start,G,mode=0,keyed=True):
    keys,F,arcs=G
    seen={};Q=deque()
    def visit(R,parent):
        k=keys[R] if keyed else R
        if k not in seen:
            seen[k]=(R,parent)
            Q.append(R)
    visit(start,None)
    while Q:
        R=Q.popleft()
        if R in F:return True,seen
        L=arcs[R]
        if mode==1:L=sorted(L)
        if mode==2:L=sorted(L,reverse=True)
        if mode==3:L=L[::-1]
        for T in L:visit(T,R)
    return False,seen
