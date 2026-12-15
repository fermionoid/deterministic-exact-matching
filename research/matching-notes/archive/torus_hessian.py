"""Test Hessian rank for circulant products."""
from peter_pf import *
def matrix(n,s):
    m=n//2
    V=[[1]+[0]*(n-1)]
    for d in range(m):
        v=V[-1]
        V.append([v[(i+1+s)%n]+v[(i-1-s)%n]-v[(i+1-s)%n]-v[(i-1+s)%n] for i in range(n)])
    p=conv([0]+[n*v[0]//2 for v in V[1:]])
    X=[[v[(i+1)%n]-v[(i-1)%n] for i in range(m+1)] for v in V]
    Y=[[v[(i+s)%n]-v[(i-s)%n] for i in range(m+1)] for v in V]
    S=[[sum(V[a][i]*V[d-a][i]-V[a][0]*V[d-a][0] for a in range(d+1))-sum(X[a][i]*Y[d-1-a][i] for a in range(d)) for i in range(1,m+1)] for d in range(m+1)]
    return p,S
def kernel(S,mod=1000000007):
    R={};deps=[]
    for d,v in enumerate(S):
        if not d:continue
        v=[x%mod for x in v]
        for i in range(len(v)):
            if v[i]:
                if i not in R:
                    a=pow(v[i],-1,mod);R[i]=[a*x%mod for x in v]
                    break
                v=[(x-v[i]*y)%mod for x,y in zip(v,R[i])]
        else:deps.append(d)
    return deps
if __name__=='__main__':
    for n in range(5,82,2):
        bad=[]
        for s in range(1,n//2+1):
            if gcd(n,s)>1 or min(pow(s,-1,n),n-pow(s,-1,n))<s:continue
            a,H=matrix(n,s);g=oddgap(n,s)
            z=[d for d in range(1,n//2+1) if (d%2==0 or d>=g) and not a[d] and not any(sum(a[d-r]*H[r][q] for r in range(1,d+1)) for q in range(n//2))]
            K=[d for d in kernel(H) if d%2==0 or d>=g]
            if K:bad.append((s,g,K,z))
        print(n,bad[:4],flush=True)
