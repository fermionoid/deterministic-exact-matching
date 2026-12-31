"""Exact F2 tests of all restrictions, quotient maps, support gluing
and the outside-degree test via linear algebra on coefficient spaces.
"""
from itertools import combinations_with_replacement as tuples
from random import Random
from collections import Counter
from functools import lru_cache

def bits(mask):
    while mask:
        x=mask&-mask
        yield x
        mask-=x

def sets(A):
    B=A
    while True:
        yield B
        if B==0:return
        B=(B-1)&A

def basis(items):
    ans={}
    for u in items:
        while u:
            t=u&-u
            if t not in ans:
                ans[t]=u;break
            u^=ans[t]
    return tuple(ans.values())

def kernel(items):
    d={}
    for i,u in items:
        comb=i
        while u:
            p=u&-u
            if p not in d:
                d[p]=u,comb
                break
            a,b=d[p];u^=a;comb^=b
        if not u:yield comb

def intersect(A,B):
    # Dependencies of the concatenated bases, mapped to their common values.
    if not A or not B:return ()
    if len(A)<len(B):return intersect(B,A)
    d={}
    common=[]
    for v in A+B:
        w=v if len(d)<len(A) else 0
        while v:
            p=v&-v
            if p not in d:
                d[p]=v,w;break
            x,y=d[p];v^=x;w^=y
        if not v:common.append(w)
    return tuple(common)

def polys(n,d):
    return [a for j in range(d+1) for a in tuples(range(n),j)]
def supp(v):
    return sum(1<<u for u in set(v))

def test(n,h,D,k,seed,param):
    X=(1<<n)-1
    I=polys(n,D)
    J=polys(n,k)
    L=polys(n,k+D)
    cod={t:1<<i for i,t in enumerate(L)}
    mul=[[cod[tuple(sorted(x+y))] for x in I] for y in J]
    defspace={(A,j):sum(1<<(b*len(J)+i) for b in range(h) for i,v in enumerate(J)
                     if len(v)<=j and not supp(v)&~A)
              for A in sets(X) for j in range(k+1)}
    kept={A:sum(1<<i for i,v in enumerate(L) if not supp(v)&~A) for A in sets(X)}
    thin={(A,j):sum(1<<i for i,v in enumerate(L)
              if sum(not (1<<u)&A for u in v)<=j) for A in sets(X) for j in range(k+1)}
    rng=Random(seed)
    trials=range(1<<(len(I)*h)) if param is None else [rng.getrandbits(len(I)*h) for _ in range(param)]
    ctr=Counter()
    for raw in trials:
        @lru_cache(None)
        def proj(j,B,A):
            M=defspace[A,j]
            return basis(v&M for v in sols[B])
        ctr["P"]+=1
        columns={}
        for i in range(h):
            coeff=[r for r in range(len(I)) if raw>>(i*len(I)+r)&1]
            for t in range(len(J)):
                columns[1<<(i*len(J)+t)]=sum(mul[t][r] for r in coeff)
        eligible=set(range(X+1))
        for j in range(k+1):
            sols={A:tuple(kernel((u,columns[u]&kept[A]) for u in bits(defspace[A,j]))) for A in sets(X)}
            defect={A:len(sols[A])-len(proj(j,X,A)) for A in sets(X)}
            valid=set()
            for A in eligible:
                for u in sets(X^A):
                    B=A|u
                    # Quotient injectivity is equality of these two kernel dimensions.
                    dim=len(sols[B])-len(proj(j,B,A))
                    assert dim==len(proj(j,X,B))-len(proj(j,X,A))
                    assert defect[B]<=defect[A]
                    ctr["quotient"]+=1
                    if u.bit_count()>D+j:
                        # All Q which lift to each maximal proper face must lift to B.
                        common=sols[A]
                        for z in bits(u):
                            common=intersect(common,proj(j,B^z,A))
                        assert len(common)==len(proj(j,B,A))
                        ctr["glue"]+=1
                if not defect[A]:
                    valid.add(A)
                    col=[columns[u]&thin[A,j] for u in bits(defspace[X,j])]
                    assert len(basis(col))==defspace[X,j].bit_count()-len(sols[X])
                    ctr["thin"]+=1
                else:
                    assert any(u.bit_count()<=D+j and defect[A|u]<defect[A]
                               for u in sets(X^A))
                    ctr["strict"]+=1
            assert X in valid
            eligible=valid
    print("n,h,D,k",n,h,D,k,ctr,flush=True)

if __name__=="__main__":
    test(3,2,1,2,103,None)
    test(4,2,1,2,104,120)
    test(5,3,2,2,105,60)

