"""Exhaustive lattice comparisons and the budget counterexample."""
from collections import Counter
from itertools import product
from random import Random

from threshold_lattice import generators, first_outside, exact
from moment_probe import add, bitlist, dual, echelon, idx


def all_samples(n,edges):
    options = [[i for i,(u,_,_) in enumerate(edges) if u==j] for j in range(n)]
    return sorted((sum(edges[i][2] for i in M),M) for M in product(*options)
                  if len({edges[i][1] for i in M})==n)


def insert(hnf, matching, m):
    # Homogenize the incidence vectors with a trailing 1. Insertion uses
    # integer unimodular row operations; no modular inverses or field ranks.
    x = [int(i in matching) for i in range(m)]+[1]
    for i in range(m+1):
        if not x[i]:
            continue
        if i not in hnf:
            hnf[i] = x if x[i]>0 else [-v for v in x]
            return
        a = hnf[i]
        while x[i]:
            q = a[i]//x[i]
            a,x = x,[u-q*v for u,v in zip(a,x)]
        hnf[i] = a if a[i]>0 else [-v for v in a]


def contained(hnf, matching, m):
    x = [int(i in matching) for i in range(m)]+[1]
    for i in sorted(hnf):
        q,r = divmod(x[i],hnf[i][i])
        if r:
            return False
        x = [u-q*v for u,v in zip(x,hnf[i])]
    return not any(x)


def check(n, edges, stats, extended=False):
    samples = all_samples(n,edges)
    out = generators(n,edges)
    assert set(out)<=set(samples)
    assert len(out)<=1+2*n*n*(n+len(edges))
    hnf, i = {},0
    for cost,M in samples:
        while i<len(out) and out[i][0]<=cost:
            insert(hnf,out[i][1],len(edges))
            i += 1
        assert contained(hnf,M,len(edges)), (edges,out,cost,M)
        stats["memberships"] += 1
    if extended:
        labels = [(-1)**j*(101+j*j) for j in range(len(edges))]
        target = sum(labels[e] for e in samples[0][1]) if samples else 0
        for q in (0,2,3,10**45+1):
            got = first_outside(n,edges,labels,target,q)
            def ok(M):
                delta = sum(labels[e] for e in M)-target
                return delta%q if q else delta
            expected = [c for c,M in samples if ok(M)]
            assert ((got is None and not expected) or
                    (got in samples and got[0]==min(expected) and ok(got[1])))
        for t in {cost for cost,_ in samples}|{0,1,-1,9}:
            ans = exact(n,edges,t)
            if ans.status=="YES":
                assert (t,ans.witness) in samples
            elif ans.status=="NO":
                assert not any(t==c for c,_ in samples)
            else:
                assert ans.status=="undecided"
            stats[ans.status]+=1
    stats["graphs"]+=1
    stats["prefixes"]+=len({c for c,_ in samples})


def obstruction():
    n = 5
    W = [int(v) for v in "01010 01101 10110 01110 01110".replace(" ","")]
    F = [int(v) for v in "22222 01000 20020 20220 00000".replace(" ","")]
    edges = [(i//5,i%5,12*w+f) for i,(w,f) in enumerate(zip(W,F))]
    samples = all_samples(n,edges)
    price_prefix = [M for c,M in samples if c<=34]
    assert price_prefix==[M for c,M in samples if sum(W[e] for e in M)<=2]
    hist = Counter(sum(F[e] for e in M)%3 for M in price_prefix)
    assert hist=={1:26,2:16}
    masks = [sum(1<<e for e in M) for M in price_prefix]
    def times(e,v):
        return tuple(sum(1<<idx(e,j) for j in bitlist(b)) for b in v)
    def square(v):
        x=(0,0)
        for i in bitlist(v[0]|v[1]):
            y=times(i,v)
            x=add(x,y if (v[0]>>i)&1 else y[::-1])
        return x
    constraints=[]
    for e in range(25):
        basis=echelon((x,0) for x in masks if (x>>e)&1)
        constraints.extend(times(e,v) for v in dual(basis,25))
    f=tuple(sum(1<<i for i,x in enumerate(F) if x==a) for a in (1,2))
    q=add(square(f),square((31,0))[::-1])
    ranks = len(echelon(constraints)),len(echelon(constraints+[q]))
    assert ranks==(282,283)
    print("budget control",hist,ranks)


if __name__=="__main__":
    rng, stats = Random(21219),Counter()
    check(0,[],stats,True)
    for n in (1,2,3):
        for table in product((None,0,1),repeat=n*n):
            E=[(i//n,i%n,w) for i,w in enumerate(table) if w is not None]
            check(n,E,stats)
    for n in range(2,8):
        for j in range(25):
            E=[(u,v,rng.randrange(-7,10)*(1 if j%3 else 10**52)+v*u)
               for u,v in product(range(n),repeat=2)
               if u==v or rng.randrange(3)==0]
            E.append((*rng.choice(E)[:2],rng.randrange(-100,100)))
            check(n,E,stats,True)
    print(stats)
    obstruction()
