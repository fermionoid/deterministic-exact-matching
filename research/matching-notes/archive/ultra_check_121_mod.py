"""Small finite-field certificates for the constructed family, not a hitting-set test."""
from ultra_check_121_family import build,circle
import numpy as np
from math import isqrt
from hashlib import sha256

p=1000003
assert all(p%i for i in range(2,isqrt(p)+1))
def coprime(A,B):
    A=list(A);B=list(B)
    while B and B[-1]==0:B.pop()
    while len(B)>1:
        factor=A[-1]*pow(B[-1],-1,p)%p
        off=len(A)-len(B)
        assert off>=0
        for j,a in enumerate(B):A[off+j]=(A[off+j]-factor*a)%p
        while A and A[-1]==0:A.pop()
        if len(A)<len(B): A,B=B,A
    return len(B)==1

def neighbors(L):
    adj=[[] for i in L]
    for u,v in circle(L):
        adj[u].append((v,1))
        adj[v].append((u,-1))
    return adj

def certify(s,weights=None,verify=None):
    U,V=build(s)
    n=len(U)
    m=n//2
    a,b=neighbors(U),neighbors(V)
    x=[1 if i<30*s and i%30<=6 else i+2 for i in range(n)]
    if weights is not None:
        x=[1]*n
        for i,lst in enumerate(a):
            a[i]=[(j,z*(weights.get(tuple(sorted((i,j))),1)%p)) for j,z in lst]
    assert n**2<p and 5*p**2<2**63 and n*(n+1)*p<2**63
    W=np.zeros((n,n),dtype=np.int64)
    links=[]
    for i,row in enumerate(a):
        L=[]
        for j,u in row:
            for k,v in b[j]:
                w=u*x[j]*v
                W[i,k]+=w
                L.append((k,w*x[k]%p))
        links.append(L)
    idx=np.array([[k for k,w in L] for L in links],dtype=np.int64)
    coeff=np.array([[w for k,w in L] for L in links],dtype=np.int64)
    W%=p
    G=np.zeros_like(W)
    c=[1]
    derivatives=[[0]*n]
    for j in range(1,m+1):
        nxt=-c[-1]*W
        for k in range(4):
            nxt+=G[idx[:,k]]*coeff[:,k,None]
        G=nxt%p
        if verify is not None: verify(j,G,U)
        derivatives.append(G.diagonal().tolist())
        c.append(sum(t*w for t,w in zip(derivatives[-1],x))*pow(2*j,-1,p)%p)
    assert c[m] and c[1:2*s+1]==[0]*(2*s)
    if weights is None:
        top=sum(pow(i,-1,p) for i in x)*prod(x)%p
    else:
        top=0
        for j in range(n):
            L=U[j+1:]+U[:j]
            top+=prod(weights.get(tuple(sorted((u,v))),1) for u,v in zip(L[::2],L[1::2]))
        top%=p
    assert c[m] in (top,-top%p)
    assert coprime(c,[j*c[j]%p for j in range(1,m+1)])
    assert all(coprime(c,c[:j]) for j in range(1,m+1))
    assert coprime(c,[row[U[0]] for row in derivatives])
    bad=[j for j,q in enumerate(zip(*derivatives)) if not coprime(c,q)]
    print('non-coprime coordinates',bad)
    if weights is None: assert not bad
    if s>=2: assert not any(derivatives[2*s])
    tag=sha256(','.join(map(str,c)).encode()).hexdigest()
    print('s,D,m,c_m,sha256',s,n,m,c[m],tag)
    return c,bad

def prod(X):
    z=1
    for w in X:z=z*w%p
    return z

if __name__=='__main__':
    for s in range(1,4):
        certify(s)

