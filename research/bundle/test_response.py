"""Small matching oracle, mixed-cell examples and an explicit zero substitution."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb
from random import Random

import response


def enumerate_pm(n, es):
    # Independent recursion on the physical edge identities.
    incident = [[] for _ in range(n)]
    for i,(u,v,_) in enumerate(es):
        incident[u].append((i,v))
        incident[v].append((i,u))
    def visit(free, current):
        if not free:
            yield tuple(current)
            return
        u = min(free)
        for i,v in incident[u]:
            if v in free:
                yield from visit(free-{u,v},current+[i])
    yield from visit(set(range(n)),[])


def sign(pm, es):
    seq = [v for i in pm for v in sorted(es[i][:2])]
    return (-1)**sum(a>b for i,a in enumerate(seq) for b in seq[i+1:])


def expansion(n, es, centre):
    by_target = [Counter() for _ in range(n//2+1)]
    matches = [set() for _ in by_target]
    for pm in enumerate_pm(n, es):
        r = sum(es[e][2] for e in pm)
        matches[r].add(tuple(sorted(pm)))
        terms = {():sign(pm,es)}
        for e in pm:
            out = {}
            for k,v in terms.items():
                out[k] = v*centre[e]
                out[tuple(sorted(k+(e,)))] = v
            terms = out
        by_target[r].update(terms)
    return [{k:v for k,v in t.items() if v} for t in by_target],matches


def series(n, es, r, p, v, centre):
    return response.interpolate([
        response._coeff(list(range(n)),es,[(x+l*y)%p for x,y in zip(centre,v)],r,p)
        for l in range(n//2+1)],p)


def test_inputs(kind, seed, count):
    rng = Random(seed)
    stats = Counter()
    for i in range(count):
        if kind=='four':
            n=4
            es=[(a,b,z-1) for j,(a,b) in enumerate(combinations(range(4),2))
                if (z:=((i+seed)//(3**j))%3)]
        else:
            n=(6,8,10)[i%3]
            es=[(a,b,rng.randrange(2)) for a,b in combinations(range(n),2)
                if rng.random()<.46]
            if es and i%4==1:
                a,b,z=rng.choice(es)
                es.extend([(a,b,z),(a,b,1-z)])
            rng.shuffle(es)
        stats['graphs']+=1
        orientation = [1 if i%3 else rng.choice((-1,1)) for _ in es]
        expanded, matches = expansion(n,es,orientation)
        p = 1009
        v = [rng.randrange(p) for _ in es]
        for r,F in enumerate(expanded):
            stats['targets']+=1
            want = [0]*(n//2+1)
            for key,value in F.items():
                for e in key:
                    value *= v[e]
                want[len(key)] = (want[len(key)]+value)%p
            got=series(n,es,r,p,v,orientation)
            assert got == want, (n,es,r,got,want)
            stats['coefficients'] += len(got)
            if F:
                order=min(map(len,F))
                stats['order_'+str(order)]+=1
                if 0<order:
                    # The direction is the centre restricted to the star or colour.
                    # A signed centre cannot be replaced by all ones here.
                    check=Counter()
                    for key,value in F.items():
                        if len(key)!=order:
                            continue
                        for e in key:
                            rest=tuple(x for x in key if x!=e)
                            a,b,c=es[e]
                            term=value*orientation[e]
                            check[(rest,a)]+=term
                            check[(rest,b)]+=term
                            check[(rest,n)]+=term*c
                    assert not any(check.values()),(i,es,orientation,r,F,check)
            ans = response.probe(n,es,r,centre=orientation,limit=5)
            stats[ans['answer']]+=1
            if ans['answer']=='yes':
                assert tuple(ans['matching']) in matches[r]
            elif ans['answer']=='no':
                assert not matches[r]
            else:
                stats['feasible_unknown']+=int(bool(matches[r]))
    return dict(stats)


def blocks(t,s,b,*,clique=True):
    """Each cell has s terminals and q=s+b+1 internal vertices on each side."""
    assert t>=1 and s>=2 and s%2==0 and b>=1
    q=s+b+1
    d=s+q
    h=t*d
    A=[i*d+j for i in range(t) for j in range(s)]
    B=[h+x for x in A]
    es=[]
    if clique:
        es.extend((u,v,1) for u,v in combinations(A+B,2))
    else:
        es.extend((u,v,1) for u in A for v in B)
    cells=[]
    for i in range(t):
        a=i*d
        c=h+a
        for j in range(s):
            for k in range(q):
                bit=int(k==j or k==j+1)
                es.extend([(a+j,c+s+k,bit),(a+s+k,c+j,bit)])
        start=len(es)
        es.extend((a+s+j,c+s+k,0) for j,k in product(range(q),repeat=2))
        cells.append(start)
    return 2*h, es, cells


def det(a,p):
    value=0
    for pi in permutations(range(len(a))):
        term=(-1)**sum(y>x for j,x in enumerate(pi) for y in pi[:j])
        for i,j in enumerate(pi):
            term*=a[i][j]
        value+=term
    return value%p


def formula(t,s,b,r,starts,v,p):
    q=s+b+1
    h=t*(s+q)
    ans=(-1)**(h*(h-1)//2+s*t+r)*comb(2*s*t,r)
    for z in starts:
        w=[[(-1)**i if i<=s else -int(i==s+1+k) for i in range(q)]
           for k in range(b)]
        a=[[sum(x[i]*v[z+i*q+j]*y[j] for i,j in product(range(q),repeat=2))
            for y in w] for x in w]
        ans*=det(a,p)
    return ans%p


def test_formula(t,s,b):
    n,es,cells=blocks(t,s,b)
    rng=Random(1731+t+2*s+3*b)
    p=1009
    count=nonzero=0
    for rep in range(2):
        v=[rng.randrange(p) for _ in es]
        for r in range(n//2+1):
            series_at_r=series(n,es,r,p,v,[1]*len(es))
            assert not any(series_at_r[:b*t])
            value=formula(t,s,b,r,cells,v,p)
            assert series_at_r[b*t]==value,(s,b,r,series_at_r[b*t],value)
            if r>2*s*t:
                assert not any(series_at_r)
            count+=1
            nonzero+=int(bool(value))
    return dict(n=n,m=len(es),order=b*t,comparisons=count,nonzero=nonzero)


def test_block(t,s,b,limit=6):
    n,es,starts=blocks(t,s,b)
    target=t*s
    out=response.probe(n,es,target,degree=0,limit=limit,recover=True)
    assert out['answer']=='yes' and out['tests']>1
    assert response._coeff(list(range(n)),es,[1]*len(es),target,out['prime'])==0
    ids=out['matching']
    assert len(ids)==n//2 and sorted(x for e in ids for x in es[e][:2])==list(range(n))
    assert sum(es[e][2] for e in ids)==target
    return dict(n=n,m=len(es),r=target,order=b*t,tests=out['tests'],
                witness=len(ids),prime=out['prime'],value=out['residue'],matching=ids)


def collision():
    rows = [30,10,5,15]
    cols = [1,2,3,4]
    core = [tuple(sorted((a-1,cols[(i+offset)%4]-1)))+(0,)
            for offset in [0,1] for i,a in enumerate(rows)]
    free=sorted(set(range(30))-{v for e in core for v in e[:2]})
    es=core+[(u,v,0) for u,v in zip(free[::2],free[1::2])]
    pms=list(enumerate_pm(30,es))
    assert len(pms)==2 and sign(pms[0],es)!=sign(pms[1],es)
    a=response.codes(es,0)
    assert sorted(a[e] for e in pms[0])==sorted(a[e] for e in pms[1])
    test=response.probe(30,es,0,degree=1,limit=6)
    assert test['answer']=='yes' and tuple(test['matching']) in {tuple(sorted(m)) for m in pms}
    return dict(n=30,cycle=sorted(a[:4]),tests=test['tests'],value=test['residue'])


def signed_centre():
    es=[(0,2,0),(0,3,0),(1,2,0),(1,3,0)]
    centre=[-1,-1,1,1]
    data,_=expansion(4,es,centre)
    weights=[data[0][(i,)] for i in range(4)]
    assert () not in data[0] and weights==[-1,1,-1,1]
    sums=[sum(weights[i]*centre[i] for i,e in enumerate(es) if v in e[:2])
          for v in range(4)]
    assert sums==[0]*4 and sum(weights[i] for i in (0,2))==-2
    return dict(linear=weights,stars=sums)


def run(kind,x=0,y=0,z=0):
    if kind=='centre':
        return signed_centre()
    if kind in ('four','random'):
        return test_inputs(kind,x,y)
    if kind=='formula':
        return test_formula(x,y,z)
    if kind=='block':
        return test_block(x,y,z)
    if kind=='collision':
        return collision()
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
