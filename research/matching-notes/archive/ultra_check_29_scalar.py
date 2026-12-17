"""Matching and coefficient checks independent of the proof scripts.
Scalar examples use integer Pfaffian coefficients, sparse rank modulo 1000003.
"""
from itertools import product,combinations
from collections import Counter
from ultra_check_29_D import graph, coeff, rank
P=1000003


def add(row,j,x):
    row[j]=row.get(j,0)+x
    if not row[j]:del row[j]


def srank(A,p=P):
    base={}
    for v in A:
        a={i:y%p for i,y in v.items() if y%p}
        while a:
            i=min(a);q=a[i]
            if i not in base:
                s=pow(q,-1,p)
                base[i]={j:v*s%p for j,v in a.items()}
                break
            for j,w in base[i].items():
                add(a,j,-q*w)
                if j in a:
                    if a[j]%p:a[j]%=p
                    else:del a[j]
    return len(base)


def match(U,E):
    if not U:
        yield (),1
        return
    a=min(U)
    for i,(x,y,c) in enumerate(E):
        if x!=a or y not in U:continue
        sig=(-1)**sum(a<j<y for j in U)
        for m,s in match(U-{x,y},E):yield (i,)+m,sig*s


def Lmatrix(n,r,E,X):
    v=2*n+1
    A=[{} for _ in range((n+2)*v)]
    ell={}
    for i,(u,w,c) in enumerate(E):
        if u==-1:
            if 0<=r-c<=n:add(ell,v*(r-c)+w,X[i])
        else:
            for j in range(n+1):
                add(A[v*(j+c)+u],v*j+w,X[i])
                add(A[v*(j+c)+w],v*j+u,-X[i])
    return A,ell


def orig(n,extras):
    return [(i,i+1,1-i%2) for i in range(2*n)]+[(-1,0,0),(-1,2*n,1)]+[
        (-1,i,c) if j==-1 else (i,j,c) for i,j,c in extras]


def ci(M,E):return sum(E[i][2] for i in M)


def run(n,r,extras):
    E=orig(n,extras)
    N,T,J=graph(n,r,extras)
    v=2*n+1
    U=set(range(-1,v));V=set(range(2*N))
    line=[(m,s) for m,s in match(U,E) if ci(m,E)==r]
    path_yes=any(all(i<2*n or E[i][0]==-1 for i in m) for m,s in line)
    known=set(range(2*n+2))
    if line:known.update(line[0][0])
    A,e=Lmatrix(n,r,E,[int(i in known) for i in range(len(E))])
    # If more than one match is present, use a large modular sample only
    # as a check, not a general deterministic test.
    if srank(A+[e])!=(n+1)*v-1+bool(line):
        A,e=Lmatrix(n,r,E,[pow(17,i*i+1,P) for i in range(len(E))])
    assert srank(A)==(n+1)*v-1
    assert srank(A+[e])==(n+1)*v-1+bool(line)
    A,e=Lmatrix(n,r,E,[int(i<2*n) for i in range(len(E))])
    assert not e and srank(A)==(n+1)*v-1
    PM=list(match(V,J))
    hist=Counter(ci(m,J) for m,s in PM)
    assert hist[T]==len(line)
    assert set(hist)==(set(range(N+1)) if line else set(range(N+1))-{T})
    connectors={i for i,(a,b,c) in enumerate(J) if a<v<=b}
    # Turning on only the two extreme supplementary edges gives 1+z^N.
    path=set(range(2*n+2*(3*n+2)))
    pathX=[int(i in path) for i in range(len(J))]
    for degree in [0,N]:
        z=[(m,s) for m,s in PM if ci(m,J)==degree and set(m)<=path|{len(J)-N,len(J)-1}]
        assert len(z)==1
        m,s=z[0]
        pathX[next(i for i in m if i in connectors)]=s
    def data(X):
        F=[0]*(N+1)
        K=[{} for _ in F];jac=[{} for _ in F]
        for m,s in PM:
            t=ci(m,J)
            assert len(connectors.intersection(m))==1
            prod=s
            for i in m:prod*=X[i]
            F[t]+=prod
            for i in m:
                d=s
                for j in m:
                    if i!=j:d*=X[j]
                if i in connectors:add(K[t],i,d)
                add(jac[t],i,d)
        return F,srank(K),srank(jac)
    F,k,g=data(pathX)
    assert F==[1]+[0]*(N-1)+[1]
    assert k==g==N+path_yes
    C=coeff(N,J);m=len(C)
    assert rank(C,[(x,) for x in pathX],1,P)==m-1+path_yes
    for t in range(1,6):
        X=[pow(137+2*t,i*i+1,P) for i in range(len(J))]
        F,k,g=data(X)
        dd=rank(C,[(x,) for x in X],1,P)
        if k==g==N+bool(line) and dd==m-1+bool(line):break
    else:raise AssertionError((n,r,extras))
    return 'path YES' if path_yes else 'later YES' if line else 'NO'


def check_small():
    counts=Counter()
    for n in [1,2]:
        allE=[(i,-1) if j==-1 else (i,j)
              for i in range(2*n+1) for j in [-1]+list(range(i+2,2*n+1))
              if j!=-1 or i not in [0,2*n]]
        cases=[[]]+[[(i,j,c)] for i,j in allE for c in [0,1]]
        cases+=[[(i,j,1-c)] for i,j,c in orig(n,[]) if i>=0]
        cases+=[[(0,-1,1)],[(2*n,-1,0)]]
        if n==1:
            cases+=[[(i,j,c),(u,v,d)] for (i,j),(u,v) in combinations(allE,2) for c,d in product(range(2),repeat=2)]
        for x in cases:
            for r in range(1,n+1):
                counts[run(n,r,x)]+=1
    print(counts)
    print('single chord n=2 r=1',run(2,1,[(0,3,0)]))


if __name__=='__main__':check_small()
