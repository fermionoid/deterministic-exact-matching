"""Independent substitution test, without reading toeplitz or Pfaffian source code."""
from math import comb,prod,factorial
from fractions import Fraction as Q
from itertools import permutations,combinations
from random import Random
from ultra_check_114_jets import ring,order_example,enumerate_pm

P=1000003
def independent(B,order):
    basis={}
    rows=[]
    for r in order:
        t=sum((a%2)<<i for i,a in enumerate(B[r]))
        while t:
            j=t.bit_length()-1
            if j not in basis:
                basis[j]=t
                rows.append(r)
                break
            t^=basis[j]
    return rows

def inv(A):
    n=len(A)
    M=[[v%P for v in row]+[int(j==i) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        k=next(j for j in range(i,n) if M[j][i])
        M[i],M[k]=M[k],M[i]
        a=pow(M[i][i],-1,P)
        M[i]=[(v*a)%P for v in M[i]]
        for k in range(n):
            if k!=i and M[k][i]:
                M[k]=[(u-v*M[k][i])%P for u,v in zip(M[k],M[i])]
    return [row[n:] for row in M]
def dot(u,v):return sum(a*b for a,b in zip(u,v))%P
def mul(A,v):return [dot(row,v) for row in A]

def trial(b,G,o,r,J,reverse,seed):
    # Relabel in cyclic order starting at o; independently permute Sidon indices.
    rng=Random(seed)
    ids=list(range(1,b+1));rng.shuffle(ids)
    q=[(2*b*b+1)*i+i*i for i in ids]
    d=[pow(2,v,P) for v in q]
    E=[]
    for i,j,c in G:
        i,j=sorted((((u-o)*(-1 if reverse else 1))%b for u in (i,j)))
        E.append((i,j,c,1 if j-i in (1,b-1) else 2,q[i]+q[j]))
    n=b//2-1
    m=b-1
    D=(n+1)*m
    B=[[0]*D for _ in range((n+2)*m)]
    ell=[0]*D
    for i,j,c,a,_ in E:
        if i==0:ell[(r-c)*m+j-1]+=a
        else:
            for l in range(n+1):
                B[(l+c)*m+i-1][l*m+j-1]+=a
                B[(l+c)*m+j-1][l*m+i-1]-=a
    order=list(range(len(B)));rng.shuffle(order)
    I=independent(B,order)
    assert len(I)==D-1
    A=[B[i] for i in I]+[ell]
    X=[d[i%m+1] for i in I]+[d[0]]
    Y=d[1:]*(n+1)
    def deriv(l):
        return [[a*pow(x*y,l,P)%P if a else 0 for a,y in zip(row,Y)] for x,row in zip(X,A)]
    K=[deriv(l) for l in range(J+1)]
    H=[0]*(J+1)
    for c,s,Q0 in enumerate_pm(range(b),E):
        if c!=r:continue
        freq=sum(pow(2,u,P) for u in Q0)
        for l in range(J+1):H[l]=(H[l]+s*pow(freq,l,P))%P
    column=[[0]*D for _ in range(J+1)]
    for i in range(1,b):
        for c,s,Q0 in enumerate_pm(set(range(1,b))-{i},E):
            freq=sum(pow(2,u,P) for u in Q0)
            col=c*m+i-1
            for l in range(J+1):
                column[l][col]=(column[l][col]+(-1)**(i-1)*s*pow(freq,l,P))%P
    for l in range(J+1):
        z=[0]*D
        for a in range(l+1):
            z=[(s+comb(l,a)*t)%P for s,t in zip(z,mul(K[a],column[l-a]))]
        assert z==[0]*(D-1)+[H[l]]
    # Solve for a normalized formal null column of T, then read the final row.
    j=next(j for j,u in enumerate(column[0]) if u)
    restricted=lambda row:row[:j]+row[j+1:]
    W=inv([restricted(row) for row in K[0][:-1]])
    u=[]
    for l in range(J+1):
        rhs=[(-row[j] if l==0 else 0) for row in K[0][:-1]]
        for a in range(1,l+1):
            rhs=[(s-comb(l,a)*t)%P for s,t in zip(rhs,mul(K[a][:-1],u[l-a]))]
        v=mul(W,rhs)
        u.append(v[:j]+[int(l==0)]+v[j:])
    Schur=[sum(comb(l,a)*dot(K[a][-1],u[l-a]) for a in range(l+1))%P for l in range(J+1)]
    for l in range(J+1):
        assert H[l]==sum(comb(l,a)*Schur[a]*column[l-a][j] for a in range(l+1))%P
    if not H[0]:
        beta=[-dot(restricted(ell),col) for col in zip(*W)]+[1]
        assert not any(dot(beta,col) for col in zip(*A))
        assert any(dot([a*b for a,b in zip(beta,X)],col) for col in zip(*A))
    return next((j for j,v in enumerate(H) if v),None)

def residue():
    # Cramer's rule on a higher-pole example.
    A=[[1,1,1],[4,1,-5],[1,1,1]]
    x=[-1,0,1];y=[0,1,3]
    def jets(i=None,j=None):
        out=[Q(0) for _ in range(10)]
        for p in permutations(range(3)):
            sign=(-1)**sum(a>b for t,a in enumerate(p) for b in p[t+1:])
            w=sign*prod(A[r][c] if c!=i else A[r][j]*x[r] for r,c in enumerate(p))
            v=sum(x[r]*y[c if c!=i else j] for r,c in enumerate(p))
            for k in range(10):out[k]+=Q(w*v**k,factorial(k))
        return out
    D=jets()
    assert not any(D[:5]) and D[5]==2
    assert any(jets(i,j)[0] for i in range(3) for j in range(3))
    def res(i,j):
        U=jets(i,j)
        v=[]
        for n in range(5):v.append((U[n]-sum(D[5+h]*v[n-h] for h in range(1,n+1)))/D[5])
        return v[-1]
    R=[[res(i,j) for j in range(3)] for i in range(3)]
    assert sum(R[i][i]*y[i] for i in range(3))==5
    assert sum(R[i][j]*R[j][i] for i in range(3) for j in range(3))==-7
    print("16R",[[int(16*q) for q in row] for row in R])

if __name__=="__main__":
    rng=Random(779)
    hist={}
    for b in (4,6,8,10):
        G0=ring(b)
        for k in range(6):
            G=G0+[(i,j,rng.randrange(2)) for i,j in combinations(range(b),2)
                    if j-i not in (1,b-1) and rng.randrange(5)<k]
            for o in range(b):
                for r in range(1,b//2):
                    v=trial(b,G,o,r,4,bool(o%2),rng.randrange(1<<24))
                    hist[v]=hist.get(v,0)+1
    for o in range(6):
        for j in range(4):
            assert trial(6,order_example(),o,1,4,bool(j%2),300+4*o+j)==1
    print("matrix tests mod",P,hist,"plus 24 order-one tests")
    residue()

