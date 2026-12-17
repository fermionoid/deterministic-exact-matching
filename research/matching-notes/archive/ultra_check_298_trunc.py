"""Check the infinitesimal congruence and order q-1 obstruction by exact Pfaffian."""
from functools import lru_cache
from math import comb,prod
from random import Random
rng=Random(298)
J=[[0,1],[-1,0]]
def transpose(X):
    return [list(row) for row in zip(*X)]
def times(A,B):
    return [[sum(x*y for x,y in zip(row,col))%q for col in transpose(B)] for row in A]
def add(*blocks):
    return [[sum(c)%q for c in zip(*rows)] for rows in zip(*blocks)]
def neg(X):
    return [[-x%q for x in row] for row in X]
def cg(A,B):
    return times(times(A,B),transpose(A))
def det(D):
    return (D[0][0]*D[1][1]-D[0][1]*D[1][0])%q
def inv(D):
    a,b=D[0]
    c,d=D[1]
    return [[x*pow(det(D),-1,q)%q for x in row] for row in [[d,-b],[-c,a]]]
def rdm(n):
    return [[rng.randrange(q) for _ in range(n)] for _ in range(n)]
def alt(n):
    A=rdm(n)
    return add(A,neg(transpose(A)))
def sl():
    a,b,c=[rng.randrange(q) for _ in range(3)]
    return [[a,b],[c,-a%q]]
def gl():
    while True:
        D=rdm(2)
        if det(D):
            return D
def diag(mats):
    n=2*len(mats)
    return [[mats[i//2][i%2][j%2] if i//2==j//2 else 0 for j in range(n)] for i in range(n)]
def pf(A):
    # A[k][i][j] is the coefficient of t^k in an alternating matrix.
    @lru_cache(None)
    def rec(mask):
        if mask==0:
            return (1,)+(0,)*(q-1)
        i=(mask&-mask).bit_length()-1
        mask^=1<<i
        coeff=[0]*q
        for j in range(i+1,len(A[0])):
            if mask>>j&1:
                f=rec(mask^(1<<j))
                s=(-1)**((mask&((1<<j)-1)).bit_count()&1)
                for k,X in enumerate(A):
                    v=s*X[i][j]
                    if v:
                        for h in range(q-k):
                            coeff[k+h]+=v*f[h]
        return tuple(x%q for x in coeff)
    out=rec((1<<len(A[0]))-1)
    rec.cache_clear()
    return out
def Lambda(f,r):
    return sum(a*comb(i,r)*(-1)**(i-r) for i,a in enumerate(f) if i>=r)%q

def check():
    m=q
    n=2*m
    Y=rdm(m)
    Z=add(Y,transpose(Y))
    ZJ=[[Z[i//2][j//2]*J[i%2][j%2]%q for j in range(n)] for i in range(n)]
    O=[[0,0],[0,0]]
    B=add(diag([J]+[O]*(m-1)),neg(ZJ))
    E=diag([O]+[J]*(m-1))
    blocks=[gl() for _ in range(m)]
    D=diag(blocks)
    Dinv=diag([inv(d) for d in blocks])
    A=diag([sl() for _ in range(m)])
    L=diag([sl()]*m)
    R=cg(D,B)
    R1=add(cg(D,E),times(A,R),times(R,transpose(A)))
    H=add(neg(A),times(times(D,transpose(L)),Dinv))
    assert add(R1,times(H,R),times(R,transpose(H)))==cg(D,add(E,times(transpose(L),B),times(B,L)))
    DT=[D,times(A,D)]+[diag([rdm(2) for _ in range(m)]) for _ in range(q-2)]
    RT=[R,R1]+[alt(n) for _ in range(q-2)]
    out=[]
    for k in range(q):
        W=add(*(times(times(DT[h],ZJ),transpose(DT[k-h])) for h in range(k+1)))
        for i,d in enumerate(blocks):
            # Replace the entire diagonal perturbation by its constant coefficient.
            for a in range(2):
                for b in range(2):
                    u,v=2*i+a,2*i+b
                    term=Z[i][i]*det(d)*J[a][b]%q if k==0 else 0
                    if k<2:
                        assert W[u][v]==term
                    W[u][v]=term
        out.append(add(RT[k],W))
    f=pf(out)
    val=prod(det(d) for d in blocks)%q
    assert f==(0,)*(q-1)+(val,), (q,f,val)
    assert all(Lambda(f,r)==val for r in range(q))
if __name__=="__main__":
    for q in (3,5,7):
        for _ in range(40):
            check()
        print(q,'40 congruences and Pfaffian leading orders OK')
