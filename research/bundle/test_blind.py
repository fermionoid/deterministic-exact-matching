"""Label-oblivious numerical tests. Only the harness sees the old layout."""
from itertools import combinations, permutations, product
from random import Random
from collections import Counter
from math import prod

import blind
from serial import Serial


def renamed(mask,q,seed):
    es=[(i//2,2+i%2,(mask>>(3-i))&1) for i in range(4)]
    g=Serial(4,es,1,q,True)
    rng=Random(seed)
    perm=list(range(g.order))
    rng.shuffle(perm)
    edges=[(perm[a],perm[b],w) for a,b,w in g.edges]
    rng.shuffle(edges)
    edges=[(v,u,c) if rng.randrange(2) else (u,v,c) for u,v,c in edges]
    return g.order,edges,g.target


def large(mask,q,seed):
    # Do not use any gadget attributes inside the algorithm.
    n,edges,r=renamed(mask,q,seed)
    got=blind.probe(n,edges,r)
    cols=f'{mask:04b}'
    truth=sum(int(cols[i])+int(cols[j])==1 for i,j in [(0,3),(1,2)])
    assert got['answer']!='yes' or truth
    assert got['answer']!='no' or not truth
    return dict(n=n,m=len(edges),r=r,cols=cols,old_terms=truth,**got)


def oracle(n,es):
    # Enumerate bijections independently. Reproduce the orientation of each
    # component by starting with its least vertex on the first shore.
    side={}
    for a in range(n):
        if a not in side:
            side[a]=0
            while True:
                before=len(side)
                for u,v,c in es:
                    if u in side:side[v]=1-side[u]
                    if v in side:side[u]=1-side[v]
                if len(side)==before:break
    rows=[i for i in range(n) if not side[i]]
    cols=[i for i in range(n) if side[i]]
    if len(cols)!=len(rows):return {}
    x=blind.primes(n)
    base=prod(x)
    E={frozenset((u,v)):c for u,v,c in es}
    scores=Counter()
    for w in permutations(cols):
        if all(frozenset(t) in E for t in zip(rows,w)):
            r=sum(E[frozenset(t)] for t in zip(rows,w))
            sign=(-1)**sum(a>b for a,b in combinations(w,2))
            scores[r]+=sign*prod(x[u]*x[v]+base for u,v in zip(rows,w))
    return scores


def small(start,count):
    stats=Counter()
    rng=Random(451+start)
    for i in range(start,start+count):
        n=6
        perm=list(range(n))
        rng.shuffle(perm)
        es=[(perm[t//3],perm[3+t%3],(i//(3**t))%3-1) for t in range(9) if i//(3**t)%3]
        rng.shuffle(es)
        match=oracle(n,es)
        for r in range(n//2+1):
            x=blind.probe(n,es,r)
            assert x['residue']==match.get(r,0)%1000003
            stats[x['answer']]+=1
        stats['graphs']+=1
    return dict(stats)


def rank_two_control():
    # The complete blue 3-by-3 board has six solutions but multiplier
    # rank at most two for every choice of the shift.
    es=[(i,j+3,0) for i,j in product(range(3),repeat=2)]
    assert oracle(6,es)[0]==0
    assert blind.probe(6,es,0)['answer']=='unknown'
    return dict(feasible=6,coefficient=0)


def run(kind,x=0,y=0,z=0):
    if kind=='small':return small(x,y)
    if kind=='large':return large(x,y,z)
    if kind=='control':return rank_two_control()
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
