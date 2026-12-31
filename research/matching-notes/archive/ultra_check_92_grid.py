"""Independent linear relaxations for distances and direct enumeration of offsets."""
import cycle_semigroup as impl
from collections import Counter
from random import Random

R=Random(9203105)
stats=Counter()


def build(n,arcs,d,X):
    return [(u+j*n,v+(j+c)*n,e) for j in range(d+1) for e,(u,v,c) in enumerate(arcs)
            if j+c<=d and u not in X and v not in X]


def dist(n,G,s,w,killed):
    if s in killed:
        return {}
    z={s:w[s%n]}
    while True:
        old=z.copy()
        for u,v,e in G:
            if u in old and v not in killed:
                h=old[u]+w[v%n]
                if v not in z or h<z[v]:
                    z[v]=h
        if old==z:
            return z


def oracle(n,G,w,d,b,D):
    C=4*b*(d+1)
    W=sum(w)
    wt=[4*b*D*v for v in w]
    K=set()
    for step in range(2*C+1):
        for s in range(n):
            z=dist(n,G,s,wt,K)
            if s+n*d in z:
                break
        else:
            return {u%n for u in K}
        if step==2*C:
            return None
        # Count directly at every integer offset. An interval of positive
        # length contains its rightmost residues, including the right endpoint.
        ways=[{u for u,h in z.items() if (h-j)%W < wt[u%n]} for j in range(W)]
        off=min(range(W),key=lambda j:len(ways[j]))
        stats["offset trials"]+=W
        stats["rounds"]+=1
        stats["nonzero offset"]+=bool(off)
        stats["length W"]+=any(wt[u%n]==W for u in z)
        stats["boundary tie"]+=any((h-off)%W==0 for h in z.values())
        assert 1<=len(ways[off])<=C*D
        K.update(ways[off])
    raise AssertionError


def check(n,arcs,X,d,b,w):
    G=build(n,arcs,d,X)
    out=impl.layered(n,arcs,d,X)
    assert sorted(G)==sorted((u,v,e) for u,row in enumerate(out) for v,e in row)
    zz=[dist(n,G,s,w,set()) for s in range(n)]
    best=min((z[s+n*d]-w[s] for s,z in enumerate(zz) if s+n*d in z),default=None)
    got=impl.light_cycle(n,out,d,w)
    assert best==(None if got is None else got[0])
    stats["networks"]+=1
    if best is None:
        return
    seq=got[1]
    assert sum(arcs[e][2] for e in seq)==d
    assert sum(w[arcs[e][0]] for e in seq)==best
    assert all(arcs[a][1]==arcs[c][0] for a,c in zip(seq,seq[1:]+seq[:1]))
    stats["walks"]+=1
    if len(set(arcs[e][0] for e in seq))!=len(seq):
        stats["repeated vertex"]+=1
    if 4*b*best<=sum(w):
        return
    stats["cuts"]+=1
    truth=oracle(n,G,w,d,b,1)
    C=4*b*(d+1)
    assert truth is not None  # all tested graphs have <2C original vertices, or end earlier
    got=impl.grid_cut(n,out,d,b,w)
    assert got==truth
    assert all(s+n*d not in dist(n,build(n,arcs,d,X|got),s,w,set()) for s in range(n))
    # Exercise the large D sweep via the same implementation with a
    # rescaled b where convenient, and check the exact oracle separately.
    if stats["cuts"]<=80:
        D=1+(2*C+1)*(2*C)*(2*C-1)//6
        full=oracle(n,G,w,d,b,D)
        assert full is not None and len(full)<=2*C*C*D
        assert impl.grid_cut(n,out,d,b*D,w)==full
        stats["full-scale comparisons"]+=1


if __name__=="__main__":
    check(1,[(0,0,1)],set(),3,1,[1])
    for _ in range(2200):
        n=R.randrange(1,13)
        d=R.randrange(1,5)
        b=R.randrange(1,4)
        X={v for v in range(n) if R.randrange(9)==0}
        w=[0 if v in X else R.randrange(1,6) for v in range(n)]
        arcs=[(R.randrange(n),R.randrange(n),R.choice([0,0,0,1,1,2,3,2**200]))
              for _ in range(R.randrange(1,n*3+3))]
        check(n,arcs,X,d,b,w)
    print(dict(stats))

