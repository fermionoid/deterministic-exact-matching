"""Physical successor and full small-layer count for two rare-event constructions."""
from itertools import combinations
from collections import Counter
from math import comb

def counts(p,S):
    m=len(p)
    succ=list(range(1,2*m))+[0]
    val=[0]*(2*m)
    for i in S:
        a=2*i
        b=2*p[i]+1
        succ[a],succ[b]=succ[b],succ[a]
        val[a]=1
        val[b]=-1
    seen=set()
    out=[]
    for i in range(2*m):
        if i in seen:
            continue
        t=0
        while i not in seen:
            t+=val[i]
            seen.add(i)
            i=succ[i]
        out.append(t)
    return sorted(out)

def nested(r):
    m=5*r
    return [(i//5*5+[1,3,5,4,2][i%5])%m for i in range(m)]

def verify_p(p):
    m=len(p)
    for x in (0,1):
        v=0
        seen=set()
        while v not in seen:
            seen.add(v)
            v=(p[v]+x)%m
        assert v==0 and len(seen)==m

def witness(r,k):
    assert 2<=k<=4*r-2 and k%2==0
    S={0,3}
    for j in range(1,r):
        if len(S)<k:S.update((5*j,5*j+1))
        if len(S)<k:S.update((5*j+3,5*j+4))
    assert len(S)==k
    return S

def verify_nested(r):
    m=5*r
    p=nested(r)
    verify_p(p)
    for k in range(2,4*r,2):
        assert counts(p,witness(r,k))==[-1,-1,2]
    if r<=3:
        for k in range(2,m-2,2):
            total=three=0
            for ss in combinations(range(m),k):
                S=set(ss)
                sig=counts(p,S)
                for j in range(r):
                    if {5*j+2,5*j+3}<=S and not {5*j+4,(5*j+5)%m}&S:
                        assert 0 in sig
                total+=0 not in sig
                three+=0 not in sig and len(sig)==3
            print("nested",m,k,three,total,comb(m,k))

def verify_shift(m):
    p=[(i+1)%m for i in range(m)]
    verify_p(p)
    for k in range(2,m-2,2):
        tr=0
        for S in combinations(range(m),k):
            zeros=sorted(set(range(m))-set(S))
            L=[(j-i-1)%m for i,j in zip(zeros,zeros[1:]+zeros[:1])]
            target=[-(l+1)//2 for l in L if l%2]
            target.append(-sum(target))
            sig=counts(p,S)
            assert sig==sorted(target)
            tr+=(len(sig)==3 and 0 not in sig)
        z=m-k
        assert tr*z==m*comb(z,2)*comb(z+k//2-2,z-1)

if __name__=='__main__':
    for r in range(1,102,2):verify_nested(r)
    for m in range(5,18,2):verify_shift(m)
    print('nested and shift checks passed')
