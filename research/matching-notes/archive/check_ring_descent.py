"""Compare both directed and undirected traversals with matchings enumerated from vertices."""
from random import Random
from itertools import product
from collections import defaultdict

from ring_descent import Ring,side,e


def chord_families(D,t):
    T=tuple(i for i in range(1,2*D,2) if side(i)==t)
    def choices(S):
        if len(S)<2:
            yield ()
            return
        u=S[0]
        yield from choices(S[1:])
        for j,v in enumerate(S[1:],1):
            for a,b in product((u,(u+1)%(2*D)),(v,(v+1)%(2*D))):
                for L in choices(S[1:j]+S[j+1:]):
                    yield (e(a,b),)+L
    return list(choices(T))


def all_matchings(G):
    W=[set() for i in range(G.n)]
    for i,j in G.E:
        W[i].add(j)
        W[j].add(i)
    P=defaultdict(set)
    R=defaultdict(set)
    def dfs(U,h,M,t):
        if not U:
            if not h and 2<=t<=G.D and t%2==0:
                P[t].add(frozenset(M))
            if len(h)==2 and t%2==0 and t<=G.D-2:
                for p,q in (h,h[::-1]):
                    R[t+2].add((frozenset(M),p,q))
            return
        a=min(U)
        if len(h)<2:
            dfs(U-{a},h+(a,),M,t)
        for b in W[a]&U:
            edge=e(a,b)
            dfs(U-{a,b},h,M|{edge},t+(edge in G.red))
    dfs(set(range(G.n)),(),set(),0)
    return P,R


def compare(D,C,stats):
    P,R=all_matchings(Ring(D,2,C))
    for r in range(2,D+1,2):
        G=Ring(D,r,C)
        R0=R[r]
        states=list(G.reverse_tree())
        assert len(states)==len(R0) and set(states)==R0
        root=G.anchor(0)[0]
        good=set()
        pred=defaultdict(set)
        for X in states:
            M,p,q=X
            assert side(p)!=side(q)
            if G.success(X):
                z=G.success(X)
                assert z in P[r]
                good.add(X)
            Y=G.forward(X)
            assert Y in R0 and Y[0]&G.chords<=M&G.chords
            pred[Y].add(X)
        for X in states:
            assert set(G.predecessors(X))==pred[X]
        assert bool(good)==bool(P[r])
        assert bool(G.search()[0])==bool(good)
        for X in (states if D<=6 else [states[-1],states[len(states)//3]]):
            path=list(G.descent(X))
            assert path[-1][0]==root and len(path)<=D*(1+len(G.chords&X[0]))
        stats[0]+=1
        stats[1]+=len(states)
        stats[2]+=len(P[r])
        stats[3]+=len(good)


def main():
    rng=Random(20261214)
    for D in range(2,17,2):
        stats=[0]*4
        if D<=8:
            cases=product(chord_families(D,0),chord_families(D,1))
            for A,B in cases:
                compare(D,A+B,stats)
        else:
            for _ in range(55 if D<16 else 20):
                # Arbitrary same-side red graph extending H.
                E=[e(i,j) for i in range(2*D) for j in range(i+2,2*D)
                   if side(i)==side(j) and (i,j)!=(0,2*D-1)]
                C=rng.sample(E,rng.randrange(1,D+1))
                compare(D,C,stats)
        print('D=%d layers=%d oriented=%d PM=%d successful=%d'%(D,*stats),flush=True)
if __name__=="__main__":
    main()
