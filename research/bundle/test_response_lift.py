"""Independent checks of the response lift, using labelled edge witnesses."""
from itertools import combinations, permutations, product
from random import Random
from pathlib import Path
import json

from response_lift import lift, contract, extend, linear_forms
from test_response import series, enumerate_pm, sign, blocks, formula
from response import _coeff, codes


def own_values(n,es,w,p):
    values=[0]*(n//2+1)
    for pm in enumerate_pm(n,es):
        term=sign(pm,es)
        for e in pm:
            term*=w[e]
        r=sum(es[e][2] for e in pm)
        values[r]=(values[r]+term)%p
    return values


def family(x,y):
    n=2*x
    if y==0:
        return n,[(i,j,(i+j)%2) for i,j in combinations(range(n),2)]
    if y==1:
        return n,[(i,j+x,int(i==j)) for i,j in product(range(x),repeat=2)]
    if y==2:
        return 4,[(0,1,0),(1,0,1),(1,0,1),(2,3,0),(0,2,1),(1,3,0)]
    if y==3:
        return 4,[(0,1,0),(0,2,0),(0,3,1)]
    raise ValueError(y)


def check(n,old,k):
    p=1009
    rng=Random(8931+n+k)
    nn,es,index=lift(n,old,k)
    expanded=0
    for pm in enumerate_pm(n,old):
        target=sum(old[e][2] for e in pm)
        check_ids=extend(pm,n,old,k,target)
        assert contract(check_ids,n,old,k,target)==sorted(pm)
        expanded+=1
    v=[rng.randrange(p) for _ in es]
    w=linear_forms(v[index:],len(old),k)
    direct=own_values(n,old,w,p)
    # All internal edges receive independent perturbations in this comparison.
    tested=0
    for r,z in enumerate(direct):
        out=series(nn,es,r,p,v,[1]*len(es))
        assert not any(out[:n//2])
        assert out[n//2]==z*pow(k//2-1,n,p)%p,(k,old,r,z,out)
        tested+=1
    # When only (0,0) of each rectangle is marked, all higher orders
    # cancel as well. Use a fresh set of multipliers and two scalar shifts.
    w=[rng.randint(1,100) for _ in old]
    values=own_values(n,old,w,p)
    for a in [2,17]:
        weights=[1]*len(es)
        for e,z in enumerate(w):
            weights[index+e*k*k]=(1+a*z)%p
        for r,val in enumerate(values):
            observed=_coeff(list(range(nn)),es,weights,r,p)
            assert observed==val*pow(a,n//2,p)*pow(k//2-1,n,p)%p
    return dict(k=k,n=n,m=len(old),order=nn,edges=len(es),round_trips=expanded,
                layers=tested,concentrated=2*len(values))


def determinant_minors(k):
    w=[]
    for omitted in range(k):
        cols=[j for j in range(k) if j!=omitted]
        det=0
        for a in permutations(cols):
            if all(x not in (i,i+1) for i,x in enumerate(a)):
                det+=(-1)**sum(u>v for i,u in enumerate(a) for v in a[i+1:])
        w.append(det)
    assert w==[k//2-1]*k
    return w


def certificate():
    t,s,b=8,4,3
    data=json.loads((Path(__file__).with_name('response-192.json')).read_text(encoding='utf8'))
    n,es,starts=blocks(t,s,b)
    ids=data['matching']
    assert len(ids)==len(set(ids))==n//2 and all(0<=i<len(es) for i in ids)
    assert sorted(x for i in ids for x in es[i][:2])==list(range(n))
    assert sum(es[i][2] for i in ids)==data['r']==s*t
    p=data['prime']
    v=[pow(2,k,p) for k in codes(es,0)]
    leading=formula(t,s,b,data['r'],starts,v,p)
    return dict(vertices=n,edges=len(es),red=data['r'],size=len(ids),
                prime=p,order=b*t,directional_leading=leading)


def run(kind,x=0,y=0,z=0):
    if kind=='check':
        return check(*family(x,y),z)
    if kind=='minor':
        return determinant_minors(x)
    if kind=='certificate':
        return certificate()
    raise ValueError(kind)


if __name__=='__main__':
    import sys
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
