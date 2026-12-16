"""Tests for the two scalar directions of the transfer identity."""
from fractions import Fraction
from math import prod
from random import Random
from itertools import combinations

from test_serial import inputs,det
from test_response import enumerate_pm,sign
from serial import Serial
from transfer import push,pull,binary,amplitudes


def old_score(g,table):
    es=g.base.original_es
    return sum(sign(pm,es)*prod(table[i] for i in pm)
               for pm in enumerate_pm(g.base.original_n,es)
               if sum(es[i][2] for i in pm)==g.base.r)


def exercise(g,rng,count):
    """Compare the two branch functions before and after clearing denominators."""
    es=g.base.original_es
    all_pm=list(enumerate_pm(g.base.original_n,es))
    tests=forced_count=conflict_count=0
    for k in range(count):
        w={}
        for (j,i),(links,gates) in g.wires.items():
            # Keep inactive sums nonzero unless a join is deliberately zeroed.
            for cell in gates:
                w[cell[1][0][2]]=rng.randint(2,5)
                w[cell[1][0][0]]=rng.choice((-1,1))
            if k%4==1 and i==0 or k%4==2 and i<2 or k%4==3 and rng.randrange(4)==0:
                w[links[0]]=0
        tables=pull(g,w)
        for j,table in enumerate(tables):
            data=[amplitudes(g,g.wires[j,i],w) for i in range(len(es))]
            forced=[e for e,(a,b) in enumerate(data) if not a]
            ends=[v for e in forced for v in es[e][:2]]
            forced_count+=bool(forced)
            conflict_count+=len(set(ends))<len(ends)
            z=prod(a for a,b in data if a)
            for pm in all_pm:
                value=prod(y if i in pm else x for i,(x,y) in enumerate(data))
                assert value==z*prod(table[i] for i in pm)
                tests+=1
        mult=[rng.randint(-2,4) for e in es]
        lifted=push(g,mult)
        reduced=pull(g,lifted)[0]
        ratio=Fraction(1,2**g.q)
        assert (reduced==[ratio*x for x in mult] or reduced==[-ratio*x for x in mult])
    return dict(products=tests,with_forced=forced_count,conflicts=conflict_count)


def check_binary(seed,count):
    rng=Random(seed)
    g=inputs(9)[1]
    for _ in range(count):
        w=[rng.choice((-1,0,1))*(1<<rng.randrange(10)) for _ in range(4)]
        edits=binary(g,w)
        assert set(edits.values())=={2}
        pulled=pull(g,edits)[0]
        exp=[Fraction(x,1<<9) for x in w]
        assert pulled==exp or pulled==[-x for x in exp]
    return count


def complete(mask,q):
    assert 0<mask<15
    cols=[(mask>>(3-i))&1 for i in range(4)]
    edges=[(i//2,2+i%2,c) for i,c in enumerate(cols)]
    g=Serial(4,edges,1,q,True)
    ref=inputs(q)[0]
    assert all(x[:2]==y[:2] for x,y in zip(g.edges,ref.edges))
    assert len(g.edges)==len(ref.edges) and g.target==ref.target
    old=[-1,1,1,1]
    w=binary(g,old)
    assert w==binary(ref,old) and len(w)==5*q and set(w.values())=={2}
    terms=sum(sum(edges[e][2] for e in pm)==1 for pm in enumerate_pm(4,edges))
    assert abs(old_score(g,old))==terms
    p=1000003
    coeff,nodes=grid(g,w,p)
    mag=(g.base.h+1)*pow(2,5*(2*q+1)-3*q,p)%p
    assert mag and coeff in (mag*terms%p,(-mag*terms)%p)
    assert bool(terms)==bool(coeff)
    return dict(colours=''.join(map(str,cols)),old_target_count=terms,
                residue=coeff,nodes=nodes,edits=len(w))


def grid(g,w,p):
    degree=min(len({e[k] for e in g.edges if e[2]}) for k in range(2))
    target=g.target
    coeff=0
    poly,fact=[1],[1]
    for i in range(degree+1):
        poly=[(a-i*b)%p for a,b in zip([0]+poly,poly+[0])]
        if i:fact.append(i*fact[-1]%p)
    for y in range(degree+1):
        z=0
        for i in range(degree+1,target,-1):
            z=(y*z+poly[i])%p
        inv=pow(fact[y]*fact[degree-y]*(-1)**(degree-y),-1,p)
        coeff=(coeff+z*inv*det(g,w,y,p))%p
    return coeff,degree+1


def common(index,q):
    gs=inputs(q)
    g=gs[index]
    pattern=[3,1,1,3]
    old=old_score(g,pattern)
    w=push(g,pattern)
    assert all(push(h,pattern)==w for h in gs)
    assert set(w.values())=={2,4} and len(w)==5*q
    p=1000003
    coeff,nodes=grid(g,w,p)
    mag=(g.base.h+1)*pow(2,5*(2*q+1)-3*q,p)%p
    assert coeff in (mag*old%p, -mag*old%p)
    assert bool(coeff)==bool(old)
    return dict(index=index,old=old,coefficient=coeff,nodes=nodes,
                changes=len(w),histogram={a:list(w.values()).count(a) for a in [2,4]})


def run(kind,x,y):
    if kind=='common':return common(x,y)
    if kind=='complete':return complete(x,y)
    if kind=='binary':return check_binary(x,y)
    if kind=='product':
        gs=inputs(9)
        gs.append(Serial(4,[(i,j,(i+j)%2) for i,j in combinations(range(4),2)],2))
        gs.append(Serial(6,[(i,j+3,int(i==j)) for i in range(3) for j in range(3)],1,bipartite=True))
        rng=Random(x)
        return [exercise(g,rng,y) for g in gs]
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))))
