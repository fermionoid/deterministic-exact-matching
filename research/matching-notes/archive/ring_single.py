"""Enumerate unordered two-hole states once by reverse search (ring_descent.md, §4)."""
from ring_descent import Ring


def parent(G,M):
    if not M&G.chords:
        return None
    q=len(M&G.chords)
    u,v=G.state(M)
    def order(p,t):
        X=M,p,t
        for i in range(1,G.D+1):
            X=G.forward(X)
            if len(X[0]&G.chords)<q:
                return i,p,t
        raise ArithmeticError('no descent in one round')
    i,p,t=min(order(u,v),order(v,u))
    return G.forward((M,p,t))[0]


def unordered(G):
    stack=[G.anchor(i)[0] for i in range(G.D)]
    while stack:
        M=stack.pop()
        yield M
        u,v=G.state(M)
        candidates={X[0] for p,t in ((u,v),(v,u)) for X in G.predecessors((M,p,t))}
        for N in sorted(candidates,key=lambda z:tuple(sorted(z))):
            if parent(G,N)==M:
                stack.append(N)


def check():
    from check_ring_descent import all_matchings,chord_families
    from itertools import product
    from random import Random
    from ring_closure import random_short
    rng=Random(130)
    for D in range(2,21,2):
        if D<=6:
            cases=[a+b for a,b in product(chord_families(D,0),chord_families(D,1))]
        else:
            cases=[random_short(D,rng,rng.randint(1,D//4)) for _ in range(20)]
        t=0
        for C in cases:
            P,R=all_matchings(Ring(D,2,C))
            for r in range(2,D+1,2):
                G=Ring(D,r,C)
                A=list(unordered(G))
                assert len(A)==len(set(A)) and set(A)=={X[0] for X in R[r]}
                t+=len(A)
        print(D,len(cases),t,flush=True)


if __name__=="__main__":
    check()
