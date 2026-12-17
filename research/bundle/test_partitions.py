"""Exact split-polynomial oracles and two tests on the physical graph.

No construction metadata is used by the matching enumeration or the
direct evaluations of the expanded matrices.
"""
from itertools import combinations,product
from collections import Counter
from math import prod
from random import Random

from test_response import enumerate_pm,sign,expansion,blocks
from test_rank_table import permute
from partitions import (twin_lift,right_twins,path_lift,path_board,board_split,
                        encode,balance,recover,target,copy_slots)
from response import pfaffian,interpolate
from blind import table,shores,_det


def split_poly(n,es):
    """All integer coefficients, indexed by red target and marked vertex set."""
    out=Counter()
    for pm in enumerate_pm(n,es):
        s=sign(pm,es)
        r=sum(es[i][2] for i in pm)
        masks=[0]
        for e in pm:
            bit=(1<<es[e][0])|(1<<es[e][1])
            masks.extend([z|bit for z in masks])
        for mask in masks:
            out[r,mask]+=s
    return {k:v for k,v in out.items() if v}


def spectra(n,es):
    n2,paths=path_lift(n,es)
    hs,pm=expansion(n,es,[1]*len(es))
    poly=split_poly(n2,paths)
    total=Counter()
    for r,terms in enumerate(hs):
        seen={mask.bit_count()//2 for k,mask in poly if k==r}
        ranks=[len(f) for f,c in terms.items() if c]
        assert bool(pm[r])==bool(seen)==bool(ranks)
        total['targets']+=1
        if ranks:
            total['feasible']+=1
            d=min(ranks)
            assert min(seen)==d and max(seen)==n2//2-d
            assert set(range(d,len(es)-n//2+1))<=seen
            if len(es)>=3*n//2-1:
                total['dense']+=1
                assert seen==set(range(d,n2//2-d+1))
            if d>0:total['cancelled']+=1
    return total


def all4():
    stats=Counter()
    for board in product(range(3),repeat=6):
        es=[(u,v,c-1) for (u,v),c in zip(combinations(range(4),2),board) if c]
        stats.update(spectra(4,es))
    return dict(stats)


def twin_rule(n,es,t):
    ref=split_poly(n,es)
    full=split_poly(*twin_lift(n,es,t))
    expected={}
    for (r,s),a in ref.items():
        for orient in range(1<<(n*(2*t-1))):
            mask=0
            for i in range(n):
                base=i*(4*t-1)
                if s>>i&1:mask|=1<<(base+4*t-2)
                for j in range(2*t-1):
                    bit=(orient>>(i*(2*t-1)+j))&1
                    mask|=1<<(base+2*j+1-bit)
            expected[r,mask]=a*(-1)**orient.bit_count()
    assert full==expected
    return len(full)


def twins():
    stats=Counter()
    for board in product(range(3),repeat=6):
        es=[(u,v,c-1) for (u,v),c in zip(combinations(range(4),2),board) if c]
        stats['graphs']+=1
        stats['terms']+=twin_rule(4,es,1)
    for es in [[(0,1,1)],[(0,1,0),(0,1,1),(0,1,0)]]:
        stats['graphs']+=1
        stats['terms']+=twin_rule(2,es,2)
    return dict(stats)


def boards(start,count):
    stats=Counter()
    h=3
    n=2*h
    for ix in range(start,start+count):
        old=[(i//h,h+i%h,(ix//(3**i))%3-1) for i in range(9) if (ix//(3**i))%3]
        ref=split_poly(n,old)
        new=split_poly(*right_twins(n,old))
        expected={}
        for (r,s),c in ref.items():
            bits=[s>>i&1 for i in range(n)]
            m=board_split(bits)
            val=c*(-1)**(h+sum(bits[h:]))
            for orient in range(1<<h):
                mask=sum(b<<i for i,b in enumerate(m))
                for i in range(h):
                    if orient>>i&1:mask^=3<<(n+2*i)
                expected[r,mask]=val*(-1)**orient.bit_count()
        assert expected==new and all(mask.bit_count()==n for r,mask in new)
        stats['graphs']+=1
        stats['terms']+=len(new)
        stats['nonempty']+=int(bool(new))
    return dict(stats)


def at(n,es,x,z,y,p):
    mat=[[0]*n for _ in range(n)]
    for u,v,c in es:
        u,v=min(u,v),max(u,v)
        val=(mat[u][v]+(1+z*x[u]*x[v])*(y if c else 1))%p
        mat[u][v]=val
        mat[v][u]=-val%p
    return pfaffian(mat,p)


def arbitrary(seed,count):
    rng=Random(seed)
    p=1000003
    stats=Counter()
    for i in range(count):
        n=2*(i%4+1)
        es=[(u,v,rng.randrange(2)) for u,v in combinations(range(n),2)
            if v==u+1 or rng.random()<.43]
        if i%4==1:es.extend([es[0],(0,1,1-es[0][2])])
        t=1+(i//4)%6
        nn,ee=twin_lift(n,es,t)
        stride=4*t-1
        x=[rng.randrange(p) for _ in range(nn)]
        z,y=rng.randrange(p),rng.randrange(p)
        if i%11==0:x[1]=x[0]
        root=at(n,es,x[stride-1::stride],z,y,p)
        child=at(nn,ee,x,z,y,p)
        delta=prod(x[u+1]-x[u] for s in range(0,nn,stride)
                   for u in range(s,s+stride-1,2))
        assert root*pow(z,n//2*(2*t-1),p)*delta%p==child
        stats['trials']+=1
        stats['nonzero']+=int(bool(child))
        stats['largest']=max(stats['largest'],nn)
    return dict(stats)


def roundtrips(seed,count):
    p=1000003
    stats=Counter()
    rng=Random(seed)
    for i in range(count):
        n=2*(1+i%4)
        es=[(u,v,rng.randrange(2)) for u,v in combinations(range(n),2)
            if v==u+1 or rng.random()<.29]
        if i%4==1:es.append(es[0])
        t=1+i%3
        pm=rng.choice(list(enumerate_pm(n,es)))
        r=sum(es[e][2] for e in pm)
        nn,ee=encode(n,es,t)
        assert len({(u,v) for u,v,c in ee})==len(ee)
        bits=balance(n,es,pm,r,t,p)
        assert len(bits)==nn and sum(bits)*2==nn
        recovered=recover(n,es,bits,r,t,p)
        assert recovered in [sorted(q) for q in enumerate_pm(n,es)
                             if sum(es[j][2] for j in q)==r]
        if nn<=130 and stats['physical']<10:
            new=target(nn,ee,bits,r,p)
            small=target(*path_lift(n,copy_slots(n,es)),bits[4*t-2::4*t-1],r,p)
            assert small and small==new
            stats['physical']+=1
        stats['trials']+=1
        stats['different']+=int(recovered!=sorted(pm))
        stats['largest']=max(stats['largest'],nn)
    return dict(stats)


def half_board():
    """Start with a board whose unit and rank-two coefficients all vanish."""
    n=6
    es=[(i,j+3,int(i==0)) for i,j in product(range(3),repeat=2)]
    assert split_poly(n,es)=={}
    n2,sub,order=path_board(n,es)
    n3,child=right_twins(n2,sub)
    old=[0]*n+[int(i!=j) for i,j in product(range(3),repeat=2) for _ in (0,1)]
    labels=[old[i] for i in order]
    bits=board_split(labels)
    p=1000003
    assert sum(bits)*2==n3
    residue=target(n3,child,bits,1,p)
    assert residue in (1,p-1)
    return dict(n=n3,m=len(child),selected=sum(bits),r=1,residue=residue)


def prime_wide(t,s):
    n,es,_=blocks(t,s,1,clique=False)
    seed=282771+t*1000+s*30+1
    es=permute(n,es,seed)
    p=1000003
    side,ok=shores(n,es)
    assert ok
    pos=[]
    size=[0,0]
    for c in side:
        pos.append(size[c])
        size[c]+=1
    positions=[]
    for (u,v,c),w in zip(es,table(n,es,p=p)):
        if side[u]:u,v=v,u
        positions.append((pos[u],pos[v],c,w))
    values=interpolate([_det(n//2,positions,y,p) for y in range(n//2+1)],p)
    assert not any(values[2*s*t+1:])
    return dict(n=n,m=len(es),feasible=2*s*t+1,hits=sum(bool(y) for y in values),
                centre=values[s*t])


def run(kind,x=0,y=0):
    if kind=='all4':return all4()
    if kind=='twins':return twins()
    if kind=='boards':return boards(x,y)
    if kind=='arbitrary':return arbitrary(x,y)
    if kind=='roundtrips':return roundtrips(x,y)
    if kind=='half':return half_board()
    if kind=='prime':return prime_wide(x,y)
    raise ValueError(kind)


if __name__=='__main__':
    import sys,json
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
