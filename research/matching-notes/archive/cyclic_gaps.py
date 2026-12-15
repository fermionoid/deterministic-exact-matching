"""Propagation of sets of chords leaving at most two odd path components."""
from collections import Counter
from itertools import combinations
from random import Random

def gaps(C,S):
    if not S:return ()
    q=sorted(j for i in S for j in C[i])
    return tuple((x,y) for x,y in zip(q,q[1:]+q[:1]) if (x-y)%2==0)

def region(C,S):
    if not S:return ()
    q=sorted(j for i in S for j in C[i])
    return tuple(zip(q,q[1:]+q[:1]))

def family(C,P):
    L={}
    for s in P:
        for i in range(len(C)):
            if i not in s:
                t=tuple(sorted(s+(i,)))
                if t not in L:
                    g=gaps(C,t)
                    if len(g)<=2:L[t]=g
    return L

def mp(C,L,key):
    h={}
    for S in sorted(L,key=key):
        g=L[S]
        h.setdefault(g,S)
    return h
def keys(C,S,g,rule):
    yield g
    if not g and rule>=1:
        for e in region(C,S):yield 'b',e
    if rule>=2:
        for i in S:yield g,i
        for i in range(len(C)):
            if i not in S:yield g,~i
    if rule>=3:
        for e in region(C,S):yield g,e
    if rule>=4:
        for i in range(len(C)):
            if i not in S:
                T=S+(i,)
                d=gaps(C,T)
                if len(d)<=2:yield g,i,d

def trial(C,rule=0,w=None,roots=()):
    n=len(C)
    if w is None:w=[1<<i for i in range(n)]
    def key(t):return sum(w[i] for i in t)
    P=Q={():()}
    miss=None
    for k in range(1,n+1):
        P=family(C,P)
        G=family(C,Q)
        true=set(P.values())
        seen=set(G.values())
        if () in true-seen:
            T=min((s for s in P if not P[s]),key=key)
            return k,T,miss
        if miss is None and true-seen:
            miss=k,len(true-seen)
        h={}
        for S in sorted(G,key=key):
            for j in keys(C,S,G[S],rule):
                h.setdefault(j,S)
        Q={t:G[t] for t in set(h.values())}
    return None

def Cb(p):
    return tuple((2*i+1,2*j) for i,j in enumerate(p))
def random_perm(n,rng):
    S=list(range(n))
    rng.shuffle(S)
    return Cb(tuple(S))
def random_gen(n,rng):
    S=list(range(2*n))
    rng.shuffle(S)
    return tuple(zip(S[::2],S[1::2]))
if __name__=='__main__':
    from tour_winding import perms
    for style in [0,1,2]:
        rng=Random(11117)
        active={0,1,2}
        for n in range(5,16):
            it=map(Cb,perms(n)) if not style and n%2 else [] if not style else ((random_gen if style==1 else random_perm)(n,rng) for _ in range(150))
            for j,C in enumerate(it):
                if j>=150:break
                for r in sorted(active):
                    z=trial(C,r)
                    if z:
                        print(style,n,r,C,z,flush=True)
                        active.remove(r)
                if not active:break
            if not active:break
            print('checked',style,n,active,flush=True)
