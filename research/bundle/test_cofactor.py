"""Independent enumerations and an explicit order-trap rescue."""
from collections import Counter
from itertools import combinations,product
from random import Random

from cofactor import evaluate
from response import codes,interpolate
from order_trap import packet,_det
from test_response import enumerate_pm,sign


def check(n,es,w,stats):
    p=1009
    got,ranks=evaluate(n,es,w,p)
    chis=[0]*(n//2+1)
    partials=[[0]*len(es) for _ in chis]
    for pm in enumerate_pm(n,es):
        sg=sign(pm,es)
        r=sum(es[e][2] for e in pm)
        val=sg
        for i in pm: val*=w[i]
        chis[r]+=val
        for i in pm:
            ans=sg
            for j in pm:
                if i!=j: ans*=w[j]
            partials[r][i]+=ans
    for r,(val,row) in enumerate(got):
        assert val==chis[r]%p and row==[x%p for x in partials[r]],(es,w,r,val,row,chis,partials)
        stats['values']+=1
        stats['partials']+=len(es)
        if not val and any(row):stats['rescues']+=1
    for rk in ranks:
        if rk==n:stats['full_rank']+=1
        elif rk==n-2:stats['defect_two']+=1
        else:stats['deeper']+=1


def test_random(seed,count):
    rng=Random(seed)
    stats=Counter()
    for j in range(count):
        n=2+2*(j%5)
        es=[(u,v,rng.randint(0,1)) for u,v in combinations(range(n),2) if rng.random()<.45]
        if es and j%2:
            u,v,c=rng.choice(es)
            es.extend([(v,u,c),(u,v,1-c)])
        w=[rng.randint(-3,3) if j%4 else 1 for _ in es]
        check(n,es,w,stats)
    return dict(stats)


def exhaustive():
    stats=Counter()
    for col in product([-1,0,1],repeat=6):
        es=[(u,v,c) for (u,v),c in zip(combinations(range(4),2),col) if c>=0]
        check(4,es,[1]*len(es),stats)
    return dict(stats)


def repair(degree):
    n,es,_,_,_=packet()
    p=1000003
    w=[(1+pow(2,x,p))%p for x in codes(es,degree)]
    data,ranks=evaluate(2*n,es,w,p,9)
    assert all(x==0 for x,row in data)
    indices=[i for i in range(len(es)) if all(row[i] for _,row in data)]
    recovered=[r for r,(_,row) in enumerate(data) if any(row)]
    if not indices:
        return dict(ranks=ranks,recovered=recovered,common=0)
    k=indices[0]
    w[k]+=1
    values=[]
    for y in range(10):
        a=[[0]*n for _ in range(n)]
        for (u,v,c),x in zip(es,w):
            a[u][v-n]=(y*x if c else x)%p
        values.append(_det(a,p))
    result=interpolate(values,p)
    assert all(result)
    assert result==[(-row[k] if n*(n-1)//2%2 else row[k])%p for val,row in data]
    return dict(ranks=ranks,recovered=recovered,common=len(indices),first=k,arc=es[k],
                new_determinant=result)


def run(kind,x=0,y=0):
    if kind=='random':return test_random(x,y)
    if kind=='four':return exhaustive()
    if kind=='repair':return repair(x)
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
