from itertools import combinations, permutations
from collections import defaultdict, Counter
def cycles(m):
    for t in permutations(range(1,m)):
        Q=(0,)+t
        A=[None]*m
        for u,v in zip(Q,Q[1:]+Q[:1]):A[u]=v
        yield tuple(A)
def hist(P):
    m=len(P)
    H=[[] for _ in range(m+1)]
    for A in range(1<<m):
        X=tuple(i for i in range(m)if A>>i&1)
        Y=[P[i] for i in X]
        if all(x<=y<w for x,y,w in zip(X,sorted(Y),X[1:]+(m,))):
            sign=(-1)**sum(u>v for u,v in combinations(Y,2))
            H[len(X)].append((A,sum(Y)-sum(X),sign))
    return H
def xorproof(H,t):
    m=len(H)-1
    Z={}
    for k in range(len(H)):
        if k==t:continue
        for j in {k,2*t-k}:
            if not k<=j<=m:continue
            for a,_,_ in H[k]:
                for b,_,_ in H[j]:
                    q=a^b;rhs=int(k!=j);proof={(a,b)}
                    while q:
                        pivot=q&-q
                        if pivot not in Z:
                            Z[pivot]=rhs,proof;break
                        val,pp=Z[pivot]
                        q^=a_dummy(pp);rhs^=val;proof^=pp
                    if not q and rhs:return proof
def a_dummy(pp):
    v=0
    for a,b in pp:v^=a^b
    return v
def tiny():
    for m in range(2,9):
        z=Counter();best=100
        for P in cycles(m):
            H=hist(P)
            for t,B in enumerate(H):
                if B:
                    ell=min(b[1] for b in B)
                    L=[(a,s) for a,d,s in B if d==ell]
                    if sum(s for a,s in L)==0:
                        z[1]+=1
                        if z[1]==1:print('cancel',m,t,P,ell,L,flush=True)
                        if all(sum(s for a,s in L if a>>i&1)==0 for i in range(m)):
                            z[3]+=1
                            if z[3]==1:print('pin',m,t,P,ell,L,flush=True)
                else:
                    z[0]+=1
                    cert=xorproof(H,t)
                    if cert:
                        z[2]+=1
                        if len(cert)<best:
                            best=len(cert);print('gap',m,t,P,cert,[len(L) for L in H],flush=True)
        print(m,z,flush=True)
if __name__=='__main__':tiny()
