"""Directly enumerate all d-edge matchings of A, independently recompute Pf signs."""
from itertools import combinations
from functools import lru_cache
from math import comb
from sys import argv

B = [28,22,0,4,16,8,35,33,41,39,2,10,12,14,31,27,32,29,34,25,11,23,
     40,36,38,17,42,1,3,5,7,9,19,15,21,13,6,18,24,30,37,26,20]
D=len(B)
A=list(range(D))


def edges(C):
    return [(C[i-1],C[i]) for i in range(D)]


def pf(C,I):
    E=set(edges(C))
    @lru_cache(None)
    def rec(T):
        if not T:
            return 1
        v=T[0]
        z=0
        for j in range(1,len(T)):
            w=T[j]
            h=((v,w) in E)-((w,v) in E)
            if h:
                z+=(-1)**(j+1)*h*rec(T[1:j]+T[j+1:])
        return z
    return rec(tuple(I))


def spectrum(d):
    masks=[(1<<v)|(1<<w) for v,w in edges(A)]
    neighbors=[0]*D
    for v,w in edges(B):
        neighbors[v]|=1<<w
        neighbors[w]|=1<<v
    total=0
    terms={}
    for F in combinations(masks,d):
        used=0
        for pair in F:
            if used&pair:
                break
            used|=pair
        else:
            total+=1
            # The first retained vertex must have a B-neighbor.
            if not (used&neighbors[(used&-used).bit_length()-1]):
                continue
            # Every nonempty proper induced subgraph of B has a vertex
            # with at most one surviving neighbor. Force its unique pair.
            left=used
            while left:
                test=left
                while test:
                    v=test&-test
                    part=left&neighbors[v.bit_length()-1]
                    if not part&(part-1):
                        break
                    test^=v
                assert test
                if not part:
                    break
                left^=v|part
            if not left:
                I=tuple(i for i in A if used>>i&1)
                s=pf(A,I)*pf(B,I)
                assert s and I not in terms
                terms[I]=s
    assert total==D*comb(D-d,d)//(D-d)
    print(d,total,terms if len(terms)<=4 else len(terms))
    return terms


assert sorted(B)==A
assert set(map(frozenset,edges(B))).isdisjoint(map(frozenset,edges(A)))
S,T=spectrum(2),spectrum(3)
if "--all" in argv:
    spectrum(4)
V=spectrum(5)
assert len(S)==len(T)==len(V)==1
s,t=next(iter(S)),next(iter(T))
assert not set(s)&set(t)
assert V=={tuple(sorted(s+t)):S[s]*T[t]}

