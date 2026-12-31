"""Search compressed alternating cycles. C edges marked by even/odd consecutive endpoints."""
from itertools import combinations
from random import Random
from collections import Counter
import sys


def find(n,extra,weights=None):
    # Edges numbered: 0..n-1 from 2i+1 to 2i+2, then chords. Negative pairs implicit.
    E=[(2*i+1,(2*i+2)%(2*n)) for i in range(n)]+list(extra)
    adj=[[] for _ in range(2*n)]
    for i,(u,v) in enumerate(E):
        adj[u].append((v,i))
        adj[v].append((u,i))
    W=[1]*len(E) if weights is None else weights
    full=(1<<n)-1
    bound=sum(W[:n])
    spans={}
    label=1
    can=0
    cycles=[]
    for a in range(n):
        stack=[(2*a+1,1<<a,0,0)]
        while stack:
            x,seen,mask,w=stack.pop()
            for y,i in adj[x]:
                A=y//2
                if A<a:continue
                if A!=a and (seen>>A)&1:continue
                D=w+W[i]
                T=mask|(1<<i)
                if y==2*a:
                    if D<=0:return
                    if T!=full and D<=bound:
                        cycles.append(T)
                        can|=T
                        # Reduce with low-index chord pivot? eliminate high bits
                        while T:
                            idx=T.bit_length()-1
                            if idx in spans:T^=spans[idx]
                            else:
                                spans[idx]=T
                                break
                        if T==full:return
                elif A>a:
                    stack.append((y^1,seen|(1<<A),T,D))
    if can&full!=full:return
    D=full
    while D:
        idx=D.bit_length()-1
        if idx not in spans:break
        D^=spans[idx]
    if not D:return
    label=1<<idx
    for idx in sorted(spans):
        if bin(spans[idx]&label).count('1')%2:
            label^=1<<idx
    assert bin(label&full).count('1')%2==1 and all(not bin(label&t).count('1')%2 for t in cycles)
    return label,cycles


def poss(n,flips=True):
    return [(a,b) for a,b in combinations(range(2*n),2)
            if b-a!=1 and b-a!=2*n-1 and (a%2==b%2 or not flips)]


if __name__=='__main__':
    rng=Random(213)
    for n in range(3,9):
        E=poss(n)
        iters=range(1<<len(E)) if n<=4 else range(50000)
        for it in iters:
            S=[e for i,e in enumerate(E) if it>>i&1] if n<=4 else rng.sample(E,rng.randint(4,min(2*n,len(E))))
            a=find(n,S)
            if a:
                print('HIT',n,it,S,a,flush=True)
                break
        else:print('no',n,flush=True)
