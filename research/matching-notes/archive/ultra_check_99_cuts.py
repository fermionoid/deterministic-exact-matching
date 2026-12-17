"""Exact symbolic span pruning and independent linkage enumeration."""
from functools import lru_cache
from itertools import combinations,product
from collections import Counter,defaultdict
from random import Random
rng=Random(9904)
stats=Counter()

def clean(poly):
    return {t:a for t,a in poly.items() if a}
def mul(x,y):
    out=Counter()
    for a,b in x.items():
        for c,d in y.items():
            # Each digit is degree on one edge, sum below 32.
            out[a+c]+=b*d
    return clean(out)
def extend(W,column):
    out=defaultdict(Counter)
    for m,row in W.items():
        for j,col in column.items():
            if (m>>j)&1:continue
            sign=(-1)**((m>>(j+1)).bit_count())
            for e,k in mul(row,col).items():
                out[m|1<<j][e]+=k*sign
    return {m:clean(c) for m,c in out.items() if clean(c)}

def answers(n,d,E):
    # Enumerate paths, then check disjoint tuples, independently of the determinant.
    def one(v,nodes,c):
        if v>=n-d:
            yield nodes|{v},c
        for u,w,b in E.values():
            if u==v:
                yield from one(w,nodes|{u},c+b)
    return {sum(w for p,w in fam) for fam in product(*(one(i,set(),0) for i in range(d)))
            if sum(len(p) for p,w in fam)==len(set().union(*(p for p,w in fam)))}

def check(n,d,k,E):
    h=(k+1)*d
    @lru_cache(None)
    def side(v,pre):
        out=defaultdict(Counter)
        if pre and v<d:out[v*(k+1)][0]=1
        if not pre and v>=n-d:out[(v-n+d)*(k+1)][0]=1
        for i,(u,w,b) in E.items():
            if (w if pre else u)!=v:continue
            for j,y in side(u if pre else w,pre).items():
                if j%(k+1)+b<=k:
                    for a,c in y.items():out[j+b][a+32**i]+=c
        return dict(out)
    wanted={b for b in answers(n,d,E) if b<=k}
    for cut in range(d,n-d+1):
        side.cache_clear()
        cross=[e for e,(u,v,c) in E.items() if u<cut<=v]
        assert len(cross)<32
        wedge={0:{0:1}}
        drop=[]
        for e in cross:
            u,v,b=E[e]
            c={(j+b)*h+l:mul(p,q) for j,p in side(u,True).items()
                  for l,q in side(v,False).items() if j%(k+1)+b<=k}
            extended=extend(wedge,c)
            if extended:wedge=extended
            else:
                if c:stats["nontrivial drops"]+=1
                drop.append(e)
        for e in drop:del E[e]
        assert wanted=={b for b in answers(n,d,E) if b<=k}
        stats["drops"]+=len(drop)
        stats["cuts"]+=1
    stats["instances"]+=1
    stats["targets present"]+=len(wanted)

def plain_counter():
    # States t0,t1 feed w, then v in the reversed network. Histories in
    # which v is reachable retain both the chosen root and w.
    for root in (0,1):
        for mask in range(16):
            if not any((mask>>j)&1 for j in (root,2,3)):
                stats["plain-vector witnesses"]+=1
                # p at the root and at w span all p, even with faults.
                P=[(1,0),(0,1),(2,3),(1,0)]
                assert P[root][0]*P[2][1]!=P[2][0]*P[root][1]
    # p_w=(a,b), q_w=(x,y), q_v=z*q_w; the functional uses C_12=b*x,
    # C_21=-a*y. A nonzero evaluation suffices to witness nonvanishing.
    a,b,x,y,z=2,3,5,7,11
    C=lambda p,q:b*x*p[0]*q[1]-a*y*p[1]*q[0]
    assert C((1,0),(1,0))==C((0,1),(0,1))==C((a,b),(x,y))==0
    assert C((1,0),(x*z,y*z))!=0

if __name__=="__main__":
    plain_counter()
    for i in range(360):
        d=rng.randint(1,2)
        k=rng.randint(0,2)
        n=2*d+rng.randint(1,4)
        E=[(x,y,rng.randint(0,2)) for x in range(n-d) for y in range(max(x+1,d),n)
           if rng.random()<.27]
        for u in range(d):E.append((u,n-d+u,rng.randint(0,1)))
        E.append(rng.choice(E))
        check(n,d,k,dict(enumerate(E)))
    print(stats)

