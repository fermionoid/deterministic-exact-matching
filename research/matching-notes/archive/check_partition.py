"""Exhaustive checks of feasibility, returned partitions and tree criterion."""
from itertools import combinations
from random import Random
from partition_chords import *
from signed_partition import partition,pairs

def pairing(V):
    if not V:
        yield []
        return
    for i in range(1,len(V)):
        for H in pairing(V[1:i]+V[i+1:]):
            yield [(V[0],V[i])]+H

def word(M,P):
    a=[None]*(2*len(M))
    for j,e in enumerate(M):
        for i in e:a[i]=(j,1 if (P>>i)&1 else -1)
    return a

def tree(M):
    G=[{i} for i in range(len(M))]
    for i,(u,v) in enumerate(M):
        for j,(a,b) in enumerate(M[:i]):
            if (min(u,v)<a<max(u,v))^(min(u,v)<b<max(u,v)):
                if G[i]==G[j]:return False
                U=G[i]|G[j]
                for k in U:G[k]=U
    return len(G[0])==len(M)
def no_split(M):
    n=len(M)
    # Detect any nontrivial partition directly by subset propagation.
    P=sum(1<<i for i in range(0,2*n,2))
    W=word(M,P)
    ids=set(range(n))
    via={0}
    F=(1<<n)-1
    for s in range(1,F):
        if not check_group(W,[i for i in ids if s>>i&1]):continue
        if F^s in via:return False
        via |= {r|s for r in via if not r&s}
    return True

if __name__=="__main__":
    tot=0;t=0;u=0
    assert partition_chords([])==[]
    for n in range(1,8):
        for M in pairing(list(range(2*n))):
            T=tree(M)
            assert T==no_split(M)
            t+=1;u+=T
            if n<=4:
                for z in combinations(range(2*n),n):
                    P=sum(1<<j for j in z)
                    A=partition_chords(word(M,P))
                    assert (A is None)==(partition(M,P)[0] is None)
                    tot+=1
        print(n,t,u,tot,flush=True)
    rng=Random(43224)
    for j in range(2500):
        n=rng.randint(2,10); M=pairs(n,rng)
        P=sum(1<<i for i in rng.sample(range(2*n),n))
        A=partition_chords(word(M,P))
        assert (A is None)==(partition(M,P)[0] is None)
    for j in range(240):
        n=rng.randint(12,60);M=pairs(n,rng)
        P=sum(1<<i for i in range(0,2*n,2))
        A=partition_chords(word(M,P))
        assert A is not None
    print('all OK',t,u,tot,2500,240)
