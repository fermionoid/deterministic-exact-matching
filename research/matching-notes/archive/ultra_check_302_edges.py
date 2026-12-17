"""Signed physical-edge sum versus an independent dual-number Pfaffian ratio."""
from functools import lru_cache
from random import Random
rng=Random(302)
def inv(K):
    n=len(K)
    A=[r+[int(i==j) for j in range(n)] for i,r in enumerate(K)]
    for i in range(n):
        j=next(h for h in range(i,n) if A[h][i])
        A[i],A[j]=A[j],A[i]
        f=pow(A[i][i],-1,p)
        A[i]=[f*x%p for x in A[i]]
        for h in range(n):
            if h!=i:
                A[h]=[(x-A[h][i]*y)%p for x,y in zip(A[h],A[i])]
    return [row[n:] for row in A]
def det(x,y):
    return x[0]*y[1]-x[1]*y[0]

def trial(j,eta):
    n=2*j+4
    E=[]
    def edge(u,v,w,fac=1):
        a=rng.randrange(1,p)*fac%p
        if rng.randrange(2):
            E.append((u,v,w,a))
            return a
        E.append((v,u,w,a))
        return -a
    U=1
    for i in range(n//2):
        x=edge(2*i,2*i+1,0)
        if i<j:
            U=U*x%p
        if i==0:
            x0=x
    V=-1
    for i in range(j):
        V=V*edge(2*i+1,(2*i+2)%(2*j),int(i==0))%p
    for _ in range(3*n):
        u,v=rng.sample(range(n),2)
        edge(u,v,rng.randrange(p),eta)
    K=[[0]*n for _ in range(n)]
    dK=[[0]*n for _ in range(n)]
    for u,v,w,x in E:
        K[u][v]+=x
        K[v][u]-=x
        dK[u][v]+=w*x
        dK[v][u]-=w*x
    K=[[x%p for x in row] for row in K]
    @lru_cache(None)
    def pf(mask):
        if not mask:
            return 1,0
        i=(mask&-mask).bit_length()-1
        mask^=1<<i
        a=b=0
        for h in range(i+1,n):
            if (mask>>h)&1:
                sign=(-1)**((mask&((1<<h)-1)).bit_count()&1)
                c,d=pf(mask^(1<<h))
                a+=sign*K[i][h]*c
                b+=sign*(K[i][h]*d+dK[i][h]*c)
        return a%p,b%p
    mask=(1<<n)-1
    f,df=pf(mask)
    if not f:
        return False
    g,dg=pf(mask^3)
    derivative=(dg*f-g*df)*pow(f,-2,p)%p
    Z=[[-v%p for v in row[:2]] for row in inv(K)]
    assert Z[0][1]==g*pow(f,-1,p)%p
    a,b,c=[rng.randrange(p) for _ in range(3)]
    H=[[a,b],[c,-a]]
    Y=[[rng.randrange(p),rng.randrange(p)] for _ in range(n)]
    for i in range(2):
        Y[i]=[-sum(H[i][k]*Z[k][h] for k in range(2))%p for h in range(2)]
    val=sum(x*(w*det(Z[u],Z[v])+det(Y[u],Z[v])+det(Z[u],Y[v])) for u,v,w,x in E)%p
    assert val==-derivative%p
    if not eta:
        assert val==U*pow(x0,-1,p)*V*pow(U+V,-2,p)%p and val
        assert all(not any(r) for r in Z[2*j:])
    return True
if __name__=='__main__':
    for p in (3,5,7,19):
        for j in (1,2,3,4):
            for eta in (0,1,2):
                good=0
                while good<20:
                    good+=trial(j,eta)
        print('field',p,'signed edge sums 240, including 80 cycle-only tests')

