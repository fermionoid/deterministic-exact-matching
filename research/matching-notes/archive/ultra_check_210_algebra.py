"""Exact matrix checks, using the delivered apply and selected interfaces."""
from itertools import combinations
from math import comb
from random import Random
from third_turn import apply, selected

def turns(A):
    if not A:
        yield {}
        return
    a=A[0]
    for b in A[1:]:
        for c in A[1:]:
            if b==c:continue
            for rem in turns([i for i in A if i not in (a,b,c)]):
                yield {**rem,a:b,b:c,c:a}

def det(B):
    if not B:return 1
    n=len(B)
    scale=out=1
    for j in range(n-1):
        if B[j][j]==0:
            i=next((i for i in range(j+1,n) if B[i][j]),None)
            if i is None:return 0
            B[i],B[j]=B[j],B[i];out=-out
        for i in range(j+1,n):
            for t in range(j+1,n):
                v=B[i][t]*B[j][j]-B[i][j]*B[j][t]
                assert v%scale==0
                B[i][t]=v//scale
        scale=B[j][j]
    return B[-1][-1]*out

def inc(v):
    return tuple(x+v[i-1] for i,x in enumerate(v))

def permute(p,c):
    ans=[None]*len(p)
    for i,t in enumerate(c):ans[p[i]]=t
    return tuple(ans)

def check(n):
    rng=Random(210)
    I=range(n)
    X=[tuple(int(i in S) for i in I) for k in range(n+1) for S in combinations(I,k)]
    lookup={inc(x):x for x in X}
    assert len(lookup)==2**n
    minor_tests=valid=partial=negcuts=full=0
    for j,T in enumerate(turns(list(I))):
        full+=1
        p=tuple(T[i] for i in I)
        M=[[(sum((-1)**((a-b)%n) for b in (p[i],p[(i+1)%n])))//2 for i in I] for a in I]
        assert all(sum(row)==1 and set(row)<={0,1,-1} for row in M)
        assert all(sum(row)==1 for row in zip(*M))
        assert det([r[:] for r in M])==1
        w=tuple(((-1)**i)*((1<<207)+i**4) for i in I)
        y=apply(p,w)
        assert y==tuple(sum(a*b for a,b in zip(row,w)) for row in M)
        assert apply(p,apply(p,y))==w
        for k in range(n+1):
            C=list(combinations(I,k))
            pairs=((r,c) for r in C for c in C) if j in (0,17,1000) else [(rng.choice(C),rng.choice(C))]
            for rows,cols in pairs:
                v=abs(det([[M[a][b] for b in cols] for a in rows]))
                assert not v&(v-1)
                minor_tests+=1
        for x in X:
            b=permute(p,inc(x))
            y=apply(p,x)
            assert inc(y)==b
            ok=b in lookup
            assert ok==(set(y)<={0,1})
            excess=sum(a*a for a in y)-sum(x)
            assert excess>=0 and excess%2==0 and (excess==0)==ok
            sx=tuple(1-2*u for u in y)
            assert sum(a*a for a in sx)-n==4*excess
            if 0<2*sum(x)<n:
                S=[i for i,a in enumerate(x) if a]
                try:
                    r=selected(p,S)
                except ValueError:
                    assert not ok
                else:
                    assert ok and r==tuple(i for i in I if y[i])
                if not ok:continue
                valid+=1
                # Sign reading, directly compare cyclic distances.
                val=tuple(1-a for a in b)
                assert sum(val)==n-2*sum(x)
                for order in (I,p):
                    pos=[u for u,v in enumerate(order) if val[v]]
                    for u,v in zip(pos,pos[1:]+pos[:1]):
                        assert ((v-u)%n or n)%2==(val[order[u]]==val[order[v]])
                if -1 in val:partial+=1
                # Reverse-gadget vertex constraints, preserving any duplicated source edges.
                chosen=[(1,i) for i in S]+[(0,i) for i in I if not y[i]]
                deg=[0]*n
                for color,i in chosen:
                    Z=p if color else I
                    deg[Z[i]]+=1;deg[Z[(i+1)%n]]+=1
                assert deg==[2]*n
    print('D, p, x, minors, in-range YES, with-negative',n,full,len(X)*full,minor_tests,valid,partial)

if __name__=='__main__':
    for n in (3,9):check(n)
