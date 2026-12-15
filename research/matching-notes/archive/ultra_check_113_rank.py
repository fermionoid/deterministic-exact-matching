"""Finite-field full rank certificates for fixed x,y; valid for all rational A."""
import numpy as np
from itertools import permutations, combinations_with_replacement
from math import gcd,isqrt
from functools import reduce

P=1000003
assert all(P%i for i in range(2,isqrt(P)+1))
perms=list(permutations(range(4)))
sign=[(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)) for p in perms]

def monoms(h,deg):
    return list(combinations_with_replacement(range(h),deg))

def relations():
    first={}
    ans=[]
    for triple in monoms(24,3):
        key=tuple(tuple(sorted(perms[p][i] for p in triple)) for i in range(4))
        if key not in first:first[key]=triple
        else:ans.append((first[key],triple))
    assert len(ans)==592
    return tuple(np.array(A) for A in zip(*ans))
REL=relations()

def pivots(A):
    n,h=A.shape
    j=0
    for k in range(h):
        R=np.flatnonzero(A[j:,k])
        if not len(R):continue
        r=j+R[0]
        if r!=j:A[[r,j]]=A[[j,r]]
        A[j,k:]=(A[j,k:]*pow(int(A[j,k]),-1,P))%P
        if j+1<n:
            mask=np.flatnonzero(A[j+1:,k])+j+1
            A[mask,k:]=(A[mask,k:]-A[mask,k,None]*A[j,k:])%P
        j+=1
        yield k
        if j==n:break

def kernel(W):
    W=W.copy()
    cols=list(pivots(W))
    free=[i for i in range(W.shape[1]) if i not in cols]
    U=np.zeros((W.shape[1],len(free)),dtype='int64')
    U[free]=np.eye(len(free),dtype='int64')
    for j in reversed(range(len(cols))):
        U[cols[j]]=-(W[j]@U)%P
    return U

def cubics(U,exact=False):
    h=U.shape[1]
    M=np.array(monoms(h,3))
    rows=np.empty((len(REL[0]),len(M)),dtype=U.dtype)
    rows.fill(0)
    for s,triples in zip((1,-1),REL):
        a,b,c=triples.T
        for r in permutations(range(3)):
            i,j,k=M[:,r].T
            # Coefficients multiplied by the factorials of multiplicities.
            tmp=U[a[:,None],i]*U[b[:,None],j]
            rows+=s*(tmp if exact else tmp%P)*U[c[:,None],k]
    return rows if exact else rows%P

def check(x,y,limit=13):
    S=[sum(u*y[p[i]] for i,u in enumerate(x)) for p in perms]
    W=np.array([[s*pow(b,k,P)%P for s,b in zip(sign,S)] for k in range(limit)],dtype='int64')
    U=kernel(W)
    assert W.shape[1]==24 and U.shape[1]==24-limit and not (W@U%P).any()
    R=cubics(U)
    return len(set(S)),len(list(pivots(R))),R.shape[1]

def rational_rank(rows):
    basis={}
    for row in rows.tolist():
        while any(row):
            j=next(i for i,a in enumerate(row) if a)
            if j not in basis:
                basis[j]=row
                break
            ref=basis[j]
            row=[ref[j]*b-row[j]*a for a,b in zip(ref,row)]
            g=reduce(gcd,row)
            if g>1:row=[v//g for v in row]
    return len(basis)

def collision_check(x,y):
    # Exact rank on the smaller subspace where all slope sums vanish.
    S=[sum(u*y[p[i]] for i,u in enumerate(x)) for p in perms]
    pivot={}
    cols=[]
    for j,z in enumerate(S):
        if z not in pivot:pivot[z]=j
        else:
            i=pivot[z]
            vec=[0]*24
            vec[j]=1
            vec[i]=-sign[i]*sign[j]
            cols.append(vec)
    if not cols:return 0,0
    R=cubics(np.array(cols,dtype='int64').T,True)
    return rational_rank(R),R.shape[1]


def adapted(x,y):
    # First coordinates are collision directions, last ones give independent
    # moments on the distinct slopes, supported on windows of 14 slopes.
    from math import lcm
    S=[sum(u*y[p[i]] for i,u in enumerate(x)) for p in perms]
    cols=[]
    for j,z in enumerate(S):
        i=S.index(z)
        if i!=j:
            vec=[0]*24
            vec[j]=1
            vec[i]=-sign[i]*sign[j]
            cols.append(vec)
    k=len(cols)
    values=sorted(set(S))
    for start in range(len(values)-13):
        v=values[start:start+14]
        den=[]
        for a in v:
            u=1
            for b in v:
                if a!=b:u*=a-b
            den.append(u)
        g=lcm(*den)
        vec=[0]*24
        for j,a in enumerate(v):
            i=S.index(a)
            vec[i]=sign[i]*(g//den[j])
        cols.append(vec)
    assert len(cols)==11
    for B in cols:
        assert all(sum(b*s*(z**e) for b,s,z in zip(B,sign,S))==0 for e in range(13))
    return list(zip(*cols)),k

def sparse_exact_rank(W):
    basis={}
    for row in W.tolist():
        q={i:z for i,z in enumerate(row) if z}
        while q:
            j=min(q)
            if j not in basis:
                g=reduce(gcd,q.values())
                basis[j]={i:v//g for i,v in q.items()}
                break
            ref=basis[j]
            g=gcd(q[j],ref[j])
            a,b=ref[j]//g,q[j]//g
            q={i:a*v for i,v in q.items()}
            for i,v in ref.items():q[i]=q.get(i,0)-b*v
            g=reduce(gcd,q.values())
            q={i:v//g for i,v in q.items() if v}
    return len(basis)

def exact_mixed(x,y):
    B,k=adapted(x,y)
    W=cubics(np.asarray(B,dtype=object),True)
    T=[i for i,m in enumerate(monoms(11,3)) if m[0]<k]
    r=len(list(pivots(np.asarray(W%P,dtype='int64'))))
    a=sparse_exact_rank(W[:,T])
    assert r==a+286-len(T)
    print("pure cubic certificate",x,y,r,a,286-len(T),flush=True)

def certify(x,y,limit=13):
    L=len({sum(u*y[p[i]] for i,u in enumerate(x)) for p in perms})
    if L<=limit:return 'slope'
    _,r,m=check(x,y,limit)
    a,b=collision_check(x,y)
    if r==m-b+a:return 'full difference'
    assert limit==13
    exact_mixed(x,y)
    return 'pure'

def smallgrid(span):
    from itertools import combinations
    from collections import Counter
    V=[(0,a,b,c) for a,b,c in combinations(range(1,span+1),3)
       if (a,b)<=(c-b,c-a) and gcd(a,b,c)==1]
    count=Counter(certify(x,y) for x,y in combinations_with_replacement(V,2))
    print("integer width",span,len(V),dict(count),flush=True)

if __name__=="__main__":
    for x,y,limit in [((0,1,4,15),(0,2,17,80),12),
                      ((0,1,2,3),(0,1,4,16),12),
                      ((0,1,4,21),(0,1,4,21),13)]:
        assert certify(x,y,limit)=='full difference'
        print(x,y,limit,check(x,y,limit),collision_check(x,y),flush=True)
    smallgrid(6)
