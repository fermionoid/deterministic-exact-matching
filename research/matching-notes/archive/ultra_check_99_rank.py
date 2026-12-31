"""Forward tensor-power rank queries. Compare exact path-polynomial minors with
a dual implementation of the read-once lifted register program (reverse
linear maps on bounded-degree polynomials). Only Python standard library.
"""
from collections import Counter,defaultdict
from itertools import combinations, permutations, product
from random import Random
from fractions import Fraction
from math import gcd
rng=Random(9903)
stats=Counter()

def clean(x):
    return {k:v for k,v in x.items() if v}

def colbasis(family):
    # Return actual input columns. Eliminate a separate sparse copy.
    piv={}
    for original in family:
        w=clean(original)
        while w:
            i=min(w)
            if i not in piv:
                piv[i]=w
                yield original
                break
            a,b=piv[i][i],w[i]
            z=gcd(a,b)
            a//=z;b//=z
            w=clean({j:a*w.get(j,0)-b*piv[i].get(j,0) for j in w.keys()|piv[i].keys()})

def times(x,y):
    z=Counter()
    for a,b in x.items():
        for c,d in y.items():
            z[tuple(sorted(a+c))]+=b*d
    return clean(z)

def terminal(colset,rowset,letters):
    # determinant, each position evaluated on a tensor monomial
    out=Counter()
    for perm in permutations(range(len(colset))):
        sg=(-1)**sum(i>j for i,j in combinations(perm,2))
        p={():sg}
        for x,y in enumerate(perm):
            for a in rowset[x]:
                p=times(p,letters[colset[y]][a])
        out.update(p)
    return clean(out)

def split_after(p,change):
    # Simultaneously replace all occurrences from one physical arc.
    # The same variable acts on every updated coordinate.
    out=defaultdict(Counter)
    for mon,v in p.items():
        terms=[(0,())]
        for a in mon:
            nxt=[]
            for e,m in terms:
                nxt.append((e,m+(a,)))
                if a in change:nxt.append((e+1,m+(change[a],)))
            terms=nxt
        for e,m in terms:out[e][tuple(sorted(m))]+=v
    return [clean(c) for c in out.values()]

def test(d,k,n,E,cands,L,tests):
    h=d*(k+1)
    # For checking, name each accumulator by the point finally reading it.
    # Only the current frontier is live. Entries not yet reached are zero.
    def reg(v,s,c):return (v*h+s*(k+1)+c)
    initial={reg(i,i,0) for i in range(d)}
    program=[]
    for u,v,w in sorted(E):
        program.append({reg(v,a,j+w):reg(u,a,j) for a in range(d) for j in range(k+1-w)})
    forms=[]
    for v,w in cands:
        forms.append([{(reg(v,a,j-w),):1} if j>=w else {}
                      for a in range(d) for j in range(k+1)])
    # Direct oracle: enumerate all source-started paths, including empty.
    pol=[[Counter() for _ in range(h)] for _ in cands]
    def walk(s,u,c,mon):
        for i,(v,w) in enumerate(cands):
            if u==v and c+w<=k:pol[i][s*(k+1)+c+w][tuple(sorted(mon))]+=1
        for e,(a,b,w) in enumerate(E):
            if a==u and c+w<=k:walk(s,b,c+w,mon+(e,))
    for s in range(d):walk(s,s,0,())
    rows=list(product(range(h),repeat=L))
    for _ in range(tests):
        t=rng.randint(1,min(len(cands),len(rows),3))
        xs=rng.sample(range(len(cands)),t)
        ys=rng.sample(rows,t)
        dp=[terminal(xs,ys,forms)]
        for op in reversed(program):
            dp=list(colbasis(c for z in dp for c in split_after(z,op)))
            stats["peak dimension"]=max(stats["peak dimension"],len(dp))
        val=any(sum(a for mon,a in z.items() if set(mon)<=initial) for z in dp)
        direct=bool(terminal(xs,ys,pol))
        assert val==direct
        stats["nonzero" if val else "zero"]+=1
        stats["highest lift"]=max(stats["highest lift"],L*t)

if __name__=="__main__":
    for _ in range(160):
        d=rng.randrange(1,4)
        k=rng.randrange(3)
        n=d+rng.randrange(2,6)
        E=[]
        for v in range(d,n):
            E.append((rng.randrange(v),v,rng.randrange(k+1)))
            for _ in range(rng.randrange(3)):
                E.append((rng.randrange(v),v,rng.randrange(k+2)))
        cand=[(rng.randrange(n),rng.randrange(k+1)) for j in range(5)]
        test(d,k,n,E,cand,rng.randint(1,3),20)
    print(stats)

