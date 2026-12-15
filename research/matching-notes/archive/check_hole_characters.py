"""Exact cofactor checks by direct edge enumeration, including nonbipartite graphs."""
from hole_characters import Transfer,parity
from itertools import product
from collections import Counter
from random import Random

def oracle(n,chords):
    g=[[] for i in range(2*n+1)]
    for i in range(2*n):g[i].append((i+1,1-i%2,0))
    for j,e in enumerate(chords):g[min(e)].append((max(e),1,1<<j))
    def visit(H):
        if not H:
            yield 0,0
            return
        i=(H&-H).bit_length()-1
        for j,c,b in g[i]:
            if H>>j&1:
                for t,x in visit(H^(1<<i)^(1<<j)):yield t+c,x^b
    for v in range(2*n+1):
        for t,s in visit((1<<(2*n+1))-1-(1<<v)):yield v,t,s.bit_count(),s

def test(n,chords,rng,stats):
    F=Transfer(n,chords)
    G=Transfer(n,chords,reduce=False)
    T=list(oracle(n,chords))
    for v,t,k in product(range(2*n+1),range(n+1),range(len(chords)+1)):
        if k>t:continue
        masks=range(1<<len(chords)) if n<=4 else [0,rng.randrange(1<<len(chords))]
        for w in masks:
            h=sum((-1)**parity(w&s) for V,U,K,s in T if (V,U,K)==(v,t,k))
            a=F.eval(v,t,k,w)
            b=G.eval(v,t,k,w)
            assert a==h==b,(n,chords,v,t,k,w,a,h,b)
            stats['sign tests']+=1
    for r in range(n+2):
        q=next(j for j,a in enumerate(F.dual) if not a)
        for extra in [None,q]:
            z=sum(1 for v,t,k,s in T for i,c in [(0,0),(2*n,1)]+([] if extra is None else [(extra,1)]) if t+c==r and i==v)
            assert F.full(r,extra)==G.full(r,extra)==z
            stats['closures']+=1
    stats['graphs']+=1

def pairings(S):
    if len(S)==1:
        yield ()
        return
    if len(S)%2:
        for u in S:
            for q in pairings(S-{u}):yield q
    elif not S:yield ()
    else:
        u=min(S)
        for v in sorted(S-{u}):
            for q in pairings(S-{u,v}):yield ((u,v),)+q

if __name__=='__main__':
    rng=Random(11107)
    for n in range(1,10):
        stats=Counter()
        if n<=3:
            for C in pairings(set(range(2*n+1))):test(n,C,rng,stats)
        else:
            for _ in range(40):
                A=list(range(2*n+1))
                rng.shuffle(A)
                m=rng.randrange(n+1)
                test(n,list(zip(A[:m],A[m:2*m])),rng,stats)
        print(n,stats,flush=True)
