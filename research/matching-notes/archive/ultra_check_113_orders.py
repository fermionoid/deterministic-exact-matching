"""Exact rational moment attacks and small Schur-complement tests (Python stdlib)."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from math import prod,lcm

def weights(A,x,y):
    d=len(A)
    ans=Counter()
    for p in permutations(range(d)):
        v=prod(A[i][p[i]] for i in range(d))
        if not v:continue
        s=sum(x[i]*y[p[i]] for i in range(d))
        sign=(-1)**sum(p[i]>p[j] for i in range(d) for j in range(i+1,d))
        ans[s]+=v*sign
    return {u:v for u,v in ans.items() if v}

def order(F):
    for j in range(len(F)):
        D=sum(b*z**j for z,b in F.items())
        if D:return j,D
    assert not F
    return None

def nullspace(rows,n):
    W=[list(map(Q,L)) for L in rows]
    P=[]
    for i in range(n):
        a=len(P)
        r=next((j for j in range(a,len(W)) if W[j][i]),None)
        if r is None:continue
        W[a],W[r]=W[r],W[a]
        W[a]=[u/W[a][i] for u in W[a]]
        for j in range(a+1,len(W)):
            W[j]=[u-v*W[j][i] for u,v in zip(W[j],W[a])]
        P.append(i)
    for i in range(n):
        if i in P:continue
        c=[Q(0)]*n
        c[i]=1
        for j in reversed(range(len(P))):
            c[P[j]]=-sum(a*b for a,b in zip(W[j],c))
        g=lcm(*(v.denominator for v in c))
        yield [int(v*g) for v in c]

def symmetric(d):
    m=d-1
    x=[2*i-m+1 for i in range(m)]+[0]
    y=[(2*d+1)**j for j in range(d)]
    L=m*(m-1)//2
    b=m if d%2 else m-1
    moments=[[0]*d for j in range(b+2)]
    for p in permutations(range(d)):
        S=sum(x[i]*y[p[i]] for i in range(d))
        z=(-1)**sum(p[i]>p[j] for i in range(d) for j in range(i+1,d))*S**L
        for j in range(b+2):
            moments[j][p[-1]]+=z
            z*=S*S
    c=next(c for c in nullspace(moments[:b],d) if len(set(c))>1)
    F=weights([[1]*d for i in range(m)]+[c],x,y)
    j,a=order(F)
    assert j>=L+2*b
    print("symmetric",d,"order",j,"bound",d*(d-1),"last row",c if d<=5 else "omitted")

def encoding(terms,distinct):
    # 2 by 2 symbolic matrix, terms (row,column,weight,coefficient), all terms handled via auxiliary pivots.
    m=2+len(terms)
    A=[[0]*m for i in range(m)]
    x,y=([1,2],[1,2]) if distinct else ([0,0],[0,0])
    M=[[[] for j in range(2)] for i in range(2)]
    for q,(i,j,w,a) in enumerate(terms,2):
        A[i][q]=a
        A[q][j]=-1
        A[q][q]=1
        M[i][j].append((w,a))
        if distinct:
            for b in range(1,2*m+2):
                u=x[i]+b
                v=y[j]+Q(x[i]*y[j]+w,b)
                if u not in x and v not in y:break
            assert u not in x and v not in y
            x.append(u); y.append(v)
        else:
            x.append(-w); y.append(1)
    residual=Counter()
    for j in range(2):
        for s,a in M[0][j]:
            for t,b in M[1][1-j]:
                residual[(s+t)*(-1 if distinct else 1)]+=(-1)**j*a*b
    L=lcm(*(z.denominator for z in y))
    shift=sum(a*b for a,b in zip(x[2:],y[2:]))
    assert weights(A,x,[int(v*L) for v in y])=={int((z+shift)*L):u for z,u in residual.items() if u}
    return sum(u!=0 for u in residual.values())

if __name__=="__main__":
    assert order(weights([[1,1,1],[4,1,-5],[1,1,1]],[-1,0,1],[0,1,3]))==(5,240)
    for d in range(3,9):symmetric(d)
    for distinct in (True,False):
        T=[(0,0,1,1),(0,1,3,1),(1,0,1,2),(1,1,3,2)]
        assert encoding(T,distinct)==0
        assert encoding(T+[(0,0,0,1)],distinct)==1
    print("encodings OK")
