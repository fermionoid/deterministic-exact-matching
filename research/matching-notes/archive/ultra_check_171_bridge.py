from itertools import combinations
from collections import defaultdict,Counter

I=(1,0,0,1)
A=(1,0,0,-1)
B=(0,1,1,0)
def bridge(n,r,extra=(),copies=()):
    L=3*n+2
    h=n+1
    T=h+r
    N=n+L+1
    b=lambda j:2*n+1+2*j
    H=[(i,i+1,1-i%2) for i in range(2*n)]+list(extra)
    path=[(i,i+1,(i-2*n)%2) for i in range(2*n+1,2*N-1)]
    orig=[(u,b(h),c) for u,c in [(0,0),(2*n,1)]+list(copies)]
    supp=[]
    for k in range(N+1):
        if k==T: continue
        d=max(0,k-n) if k<T else min(k,L+1)
        supp.append((2*(k-d),b(min(d,L)),int(d>L)))
    return 2*N,H+path+orig+supp,T

def matrix(V,E,W,p):
    d=1 if len(W[0])==1 else 2
    adj=defaultdict(list)
    for (i,j,c),w in zip(E,W):
        adj[i,c].append((j,w))
        adj[j,c].append((i,tuple(-u for u in w)))
    allowed=set(E)
    for i,j in combinations(range(V),2):
        for c in (0,1):
            if (i,j,c) in allowed: continue
            for a in range(d):
                row={}
                for u,v,sgn in [(i,j,1),(j,i,-1)]:
                    for k,w in adj[u,c]:
                        for b in range(d):
                            val=sgn*w[d*a+b]%p
                            if val: row[(k*V+v)*d+b]=val
                yield row

def rank(rows,p):
    basis={}
    for row in rows:
        while row:
            k=min(row)
            if k not in basis:
                inv=pow(row[k],-1,p)
                basis[k]={j:t*inv%p for j,t in row.items()}
                break
            mult=row[k]
            for j,t in basis[k].items():
                u=(row.get(j,0)-t*mult)%p
                if u: row[j]=u
                elif j in row: del row[j]
    return len(basis)

def rk(V,E,W,p=101):
    return rank(matrix(V,E,W,p),p)


Z=(0,0,0,0)


def verify(n,r,long=False):
    V,E,T=bridge(n,r)
    N=V//2
    m=V*(V-1)-len(E)
    h=n+1
    p=3
    # Active edges: both paths plus supplements 0,N.
    active=set(range(V-2))|{V,len(E)-1}
    assert len(active)==V
    W=[I if k in active else Z for k in range(len(E))]
    assert rk(V,E,W,p)==2*(m-1)
    if long:
        assert n%4==0 and r==1
        t=n//4
        i,j=2*n+2*t,2*n+6*t
    else:
        i,j=0,2*n
    W[i]=A;W[j]=B
    assert E[i][2]==E[j][2]==1 and not(set(E[i][:2])&set(E[j][:2]))
    dist=set(E[i][:2])
    length=0
    while not dist.intersection(E[j][:2]):
        new=dist|{v for x,y,c in E for u,v in [(x,y),(y,x)] if u in dist}
        assert new!=dist
        length+=1
        dist=new
    if long: assert length>=2*t-2
    full=rk(V,E,W,p)
    assert full==2*m
    if n==1:
        assert (V,m,T)==(14,161,3)
        W=[I]*len(E)
        W[0]=A;W[13]=B
        assert E[0]==(0,1,1) and E[13]==(2,7,1)
        assert rk(V,E,W,p)==2*m
        print('all invertible 14 vertices, mod 3 rank',2*m)
    return length


if __name__=='__main__':
    for n in range(1,7):
        for r in range(1,n+1):
            verify(n,r)
    print("bare bridges n=1..6 and all internal targets pass")
    for t in [1,2,3,4]:
        print("distance",4*t,verify(4*t,1,True))
