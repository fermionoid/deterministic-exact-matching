"""Differential tests for binary_middle. Uses only the standard library."""
from binary_middle import *
from collections import Counter
from itertools import combinations_with_replacement
from random import Random

rng = Random(9430653)
cnt = Counter()


def brute(x,k):
    d=[set() for _ in range(k+1)]
    d[0].add(0)
    for i,v in enumerate(x):
        for j in range(min(i,k-1),-1,-1):
            d[j+1].update(w^v for w in d[j])
    return d[k]


def check(x,k,targets):
    vals = brute(x,k)
    d = affine_rank(x)
    if d > min(k,len(x)-k):
        return
    cnt['instances']+=1
    for y in targets:
        p = central(x,k,y)
        assert (p is not None)==(y in vals),(x,k,y,p,vals)
        if p is not None:
            assert len(p)==len(set(p))==k and xor(x[j] for j in p)==y
            cnt['YES']+=1
        else:
            cnt['NO']+=1


def matrix_case(d,ba,rows):
    vv=[1<<i for i in range(d-1)]+[(1<<(d-1))-1]
    t=1<<(d-1)
    u=[(t if j>=ba else 0)^xor(vv[i] for i in range(d) if rows[i][j]) for j in range(d)]
    x=[v for i in range(d) for v in (u[i],u[i]^vv[i])]
    y=t^xor(u)
    assert affine_rank(x)==d and xor(x)==0
    v=from_pairs(x,y,[(2*j,2*j+1) for j in range(d)],defect=True,want_size=True)
    e=None
    for h in range(2,d+1,2):
        if any(sum(i<ba for i in I)%2 and
               2*sum(sum(rows[i][j] for j in I)%2 for i in I)==h
               for I in combinations(range(d),h)):
            e=h
            break
    assert (v[1] if v else None)==e,(d,ba,rows,v,e)
    cnt[f'cost_{e}']+=1
    return e


def test():
    for a in range(1,4):
        for m in range(1,8):
            for x in combinations_with_replacement(range(1<<a),m):
                for k in range(m//2+1):
                    check(x,k,range((1<<a)+1))
    print('exhaustive',cnt,flush=True)
    for d in range(2,12):
        for h in range(100):
            m=2*d+rng.randrange(4)*(h%2)
            x=[rng.randrange(1<<d) for _ in range(m)]
            if not h%2:
                x[-1]=xor(x[:-1])
            rng.shuffle(x)
            check(x,rng.randint(d,m-d),[rng.randrange(1<<d) for _ in range(4)])
    print('random',cnt,flush=True)
    rows=[[int(c) for c in s] for s in ['010000','100110','100000','000000','000000','000000']]
    assert matrix_case(6,5,rows)==6
    for d in (2,4,6,8,10,12,16):
        for _ in range(500):
            a=rng.randint(1,d-1)
            g=[[rng.randrange(2) if i!=j else 0 for j in range(d)] for i in range(d)]
            for i in range(a):
                for j in range(a,d):
                    g[i][j]=g[j][i]
            matrix_case(d,a,g)
    print('matrix',cnt,flush=True)

if __name__=='__main__':
    test()
