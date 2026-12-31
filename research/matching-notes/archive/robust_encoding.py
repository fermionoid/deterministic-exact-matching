"""Compact implementation of the large-modulus reduction (vertex labels are pairs)."""
from collections import defaultdict
from itertools import combinations
from math import isqrt
from operator import index
from random import Random


def next_prime(x):
    p=max(x+1,3)
    while any(p%j==0 for j in range(2,isqrt(p)+1)):
        p+=1
    return p


def fill(d,q,special,m):
    # After dropping the 2m original vertices from class special.
    sizes=[q]*d
    sizes[special]-=2*m
    blue={0:q//2}
    i=0
    for h in range(1,d):
        j=((h%2)-i)%d
        assert i!=j and j not in blue
        blue[j]=blue[i]+(sizes[j]-sizes[i] if h%2 else 0)
        i=j
    assert (2*i-1)%d==0
    blue=[blue[i] for i in range(d)]
    red=[s-b for s,b in zip(sizes,blue)]
    assert all(0<=v<=q and v%2==0 for v in blue+red)
    assert all(blue[i]==blue[-i] and red[i]==red[(1-i)%d] for i in range(d))
    return blue,red


def make(m,E,r,tiny=False):
    """Loopless input with indexed edges. Parallel edges keep their own IDs."""
    m,r=index(m),index(r)
    if m<1 or not 0<=r<=m:
        raise ValueError("invalid order or target")
    E=tuple((index(a),index(b),index(w)) for a,b,w in E)
    for a,b,w in E:
        if not (0<=a<2*m and 0<=b<2*m and a!=b and w in (0,1)):
            raise ValueError("requires loopless, bit-colored edges")
    A=m+1
    d=next_prime(max(17,m*(A+1)))
    assert d<=2*max(17,m*(A+1))
    q=16*m+4 if tiny else 4*d**40
    n=d*q//2
    j=(-A*((d+1)//2))%d
    assert (2*j)%d not in (0,1)
    blue,red=fill(d,q,j,m)
    target=sum(red)//2+r
    assert 3*target>=n and 3*target<=2*n and target%d==A*m+r
    if not tiny:
        L,K=4*d**4,64*d**4
        s=L+K
        M=5*s**3
        T=M+2*s*s+2
        B=T+2*s+2
        assert 2*(2*B*L+(L+1)*L//2)<q-1
        assert min(target,n-target)*K>s*K+n*L+K*(K+1)*T
        assert q>=(2*s+2)*M
    return (d,q,j,target,blue,red,E)


def complete(data,solution):
    """Lift an iterable of original solution edge IDs. The output is streamed."""
    d,q,j,target,blue,red,E=data
    drop=d*q-2*sum((blue[i]+red[i])//2 for i in range(d))
    solution=tuple(map(index,solution))
    if (any(e<0 or e>=len(E) for e in solution)
            or sorted(v for e in solution for v in E[e][:2])!=list(range(drop))
            or sum(E[e][2] for e in solution)!=target-sum(red)//2):
        raise ValueError("not a solution for the original target")
    for e in solution:
        u,v,w=E[e]
        yield (j,u),(j,v),w
    for w,out in enumerate((blue,red)):
        for i in range(d):
            h=(w-i)%d
            if i>h:continue
            def offset(g):return (drop if g==j else 0)+(blue[g] if w else 0)
            if i==h:
                for a in range(0,out[i],2):yield (i,offset(i)+a),(i,offset(i)+a+1),w
            else:
                for a in range(out[i]):yield (i,offset(i)+a),(h,offset(h)+a),w


def submatchings(E,n):
    at=[[] for i in range(n)]
    for e,(u,v,c) in enumerate(E):
        at[u].append((e,v));at[v].append((e,u))
    def go(U,chosen):
        if not U:
            yield tuple(chosen)
            return
        u=min(U)
        yield from go(U-{u},chosen)
        for e,v in at[u]:
            if v in U:yield from go(U-{u,v},chosen+[e])
    return go(set(range(n)),[])


def check():
    rng=Random(831)
    counts=defaultdict(int)
    for m in range(1,6):
        for _ in range(14):
            E=[(u,v,rng.randrange(2)) for u,v in combinations(range(2*m),2)
               if rng.randrange(10)<4]
            examples=list(submatchings(E,2*m))
            for r in range(m+1):
                real=make(m,E,r)
                small=make(m,E,r,tiny=True)
                d,q,j,t,blue,red,_=small
                assert real[3]%d==t%d
                counts['reductions']+=1
                found=False
                for S in examples:
                    a=sum(E[e][2] for e in S)
                    ok=(len(S)==m and a==r)
                    assert ok==((a-2*j*len(S)-t)%d==0)
                    counts['submatchings']+=1
                    if ok and not found:
                        found=True
                        witness=list(complete(small,iter(S)))
                        assert len(witness)==q*d//2
                        used={p for u,v,w in witness for p in (u,v)}
                        assert len(used)==d*q
                        assert all(0<=u<d and 0<=v<q for u,v in used)
                        assert all((u[0]+v[0])%d==w for u,v,w in witness[m:])
                        assert sum(w for u,v,w in witness)==t
                        counts['small witnesses']+=1
                if not found:
                    for g in range(1,d):
                        assert any((d*u-real[3])%g==0 for u in range(g))
                        counts['wrong smaller moduli']+=1
    for m in range(1,201):make(m,[],m//2)
    for tiny in (True,False):
        data=make(1,iter([(0,1,0),(0,1,1)]),1,tiny=tiny)
        assert next(complete(data,iter([1])))==((18,0),(18,1),1)
        for bad in ([],[0],[-1],[2],[1,1]):
            try:next(complete(data,iter(bad)))
            except ValueError:continue
            raise AssertionError(bad)
    print(dict(counts))


if __name__=='__main__':check()
