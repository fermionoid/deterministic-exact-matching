"""Look for permutations with no k-subset at odd distances in both orders."""
from random import Random
from collections import Counter
from math import exp
from time import monotonic
import sys


def rows(n,k):
    # Represent k selected labels by their odd spacings.
    def start(i,T):
        if len(T)==k:
            if n+T[0]-i & 1:
                yield T
            return
        for j in range(i+1,n-(k-len(T)-1),2):
            yield from start(j,T+[j])
    for i in range(n-k+1):
        yield from start(i,[i])


def search(n,k,seed=0,attempts=100,rounds=200):
    rng=Random(seed)
    F=list(rows(n,k))
    S={sum(1<<i for i in T) for T in F}
    inc=[[] for _ in range(n)]
    for j,T in enumerate(F):
        for i in T:
            inc[i].append(j)
    ca={}
    def between(a,b):
        if (a,b) not in ca:
            out=set(inc[a])^set(inc[b])
            ca[a,b]=ca[b,a]=tuple(out)
        return ca[a,b]
    rec=len(F)+1
    for it in range(attempts):
        pi=rng.sample(range(n),n)
        P=[sum(1<<pi[i] for i in T) for T in F]
        val=sum(v in S for v in P)
        temp=max(1, val/(2*k))
        for j in range(rounds):
            heat=temp*(1-j/rounds)**2
            u,v=rng.sample(range(n),2)
            z=(1<<pi[u])^(1<<pi[v])
            idx=between(u,v)
            delta=sum(((P[i]^z) in S)-(P[i] in S) for i in idx)
            if delta>0 and rng.random() >= exp(-delta/max(0.001,heat)):
                continue
            val+=delta
            pi[u],pi[v]=pi[v],pi[u]
            for i in idx:P[i]^=z
            if val<rec:
                assert val==sum(sum(1<<pi[i] for i in T) in S for T in F)
                rec=val
                record=pi[:]
                if not rec:break
        if not rec:break
    print(n,k,len(F),rec,record,flush=True)
    return rec,record


if __name__=='__main__':
    for n,k,steps in [(11,5,20),(13,5,100),(15,5,180),(17,5,75),(19,5,20),(17,7,40),(19,7,35),(21,7,25),(23,7,10)]:
        search(n,k,seed=n+k,attempts=steps,rounds=400)
