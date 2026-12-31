"""Independently build the binary merge tree, including long path instances.

All path vertices are chord endpoints in this check, and ordered along the
single path. An input pair may be parallel to a path edge. We explicitly
count edge multiplicities when testing for a matching bridge.
"""
from itertools import combinations
from random import Random
from singleton_core import pathcase, rare, edges

def tree(P,forced):
    n=2*len(P)
    assert sorted(t for uv in P for t in uv)==list(range(n))
    assert len(forced)<=2
    mate={x:y for u,v in P for x,y in ((u,v),(v,u))}
    def components(U,skip=None):
        unseen=set(U)
        blocks=[]
        while unseen:
            q=[min(unseen)]
            unseen.remove(q[0])
            for u in q:
                for v in [u-1,u+1]+([] if skip and u in skip else [mate[u]]):
                    if v in unseen:
                        unseen.remove(v)
                        q.append(v)
            blocks.append(set(q))
        return blocks
    def add(A,B):
        nonlocal joins,peak
        assert not(A&B)
        if A and B:joins+=1
        C=A|B
        peak=max(peak,sum(x-1 not in C for x in C))
        return C
    def combine(U):
        C=set()
        for W in components(U):
            for x in sorted(W):
                y=mate[x]
                if y<x:continue
                L=components(W,{x,y})
                if len(L)!=2:continue
                A,B=L
                if y in A:A,B=B,A
                assert x in A and y in B
                F=combine(A-{x})
                G=combine(B-{y})
                T=add(add(F,G),add(set(),{x,y}))
                assert T==W
                C=add(C,T)
                break
            else:raise AssertionError("no matching bridge")
        return C
    peak=joins=0
    C=combine(set(range(n))-{x for i in forced for x in P[i]})
    for i in forced:C=add(C,add(set(),set(P[i])))
    assert len(C)==n and joins==len(P)-1
    assert peak<=2*len(forced)+3
    return peak

def resize(P,rng):
    """Insert an odd path of three vertices replacing an endpoint.

    Both ends attach to their original path neighbors. The old chord at
    the endpoint goes to the middle and the two outside points are paired.
    Keep only steps in which the forced deletion still has a unique matching.
    """
    k=rng.randrange(len(P)*2)
    p=lambda i:i if i<k else i+1 if i==k else i+2
    return [(p(i),p(j)) for i,j in P]+[(k,k+2)]

def forward(r):
    # The A and B arcs (R_i,L_{i+1}) and (R_i,L_{i+2}) are one path.
    # Remove the latter arc from R_{r-1}. Every directed cycle hits pair 0.
    walk=[]
    for i in range(r):
        walk.extend([2*((i+1)%r),2*i+1])
    pos={x:i for i,x in enumerate(walk)}
    return [(pos[2*i],pos[2*i+1]) for i in range(r)]

def verify(seed=37):
    rng=Random(seed)
    hist={}
    total=0
    for n in (6,8,10,12,14,16):
        X=list(range(n))
        for _ in range(1000):
            rng.shuffle(X)
            P=list(zip(X[::2],X[1::2]))
            g,M=pathcase(P)
            if rare(g,M) is None:continue
            masks=[x for _,x in g.pm if x!=M]
            if not masks:continue
            pins=next(f for d in (1,2) for f in combinations(edges(M),d)
                      if not any(all(x>>j&1 for j in f) for x in masks))
            a=tree(P,pins)
            key=(len(pins),a)
            hist[key]=hist.get(key,0)+1
            total+=1
            g.rec.cache_clear()
    print("checked",total,"trees",sorted(hist.items()))
    for r in (18,35,100,250):
        print("forward vertices",2*r,"peak",tree(forward(r),(0,)))
    # Start from the non-real-separation example. Every accepted expansion
    # checks the merge implication for the designated forcing pair; we do
    # not assume that it preserves the parity label.
    P=[(9,0),(6,2),(4,8),(12,1),(10,5),(3,11),(13,7)]
    g,M=pathcase(P)
    pins=next(f for f in combinations(edges(M),2)
              if not any(all(x>>j&1 for j in f) for _,x in g.pm if x!=M))
    for _ in range(500):
        T=resize(P,rng)
        try:peak=tree(T,pins)
        except AssertionError as error:
            if str(error)!="no matching bridge":raise
            continue
        P=T
        if len(P)>=80:break
    print("expanded vertices",2*len(P),"peak",tree(P,pins))

if __name__=="__main__":verify()
