"""Exact integer Pfaffian, minor, and gradient comparisons. No mainline code."""
from functools import lru_cache
from itertools import combinations,permutations
from random import Random

def det(M):
    A=[list(r) for r in M]
    n=len(A)
    if not n: return 1
    s=1
    last=1
    for i in range(n-1):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None: return 0
        if i!=j:
            A[i],A[j]=A[j],A[i]
            s=-s
        u=A[i][i]
        for j in range(i+1,n):
            v=A[j][i]
            for k in range(i+1,n):
                A[j][k],rem=divmod(u*A[j][k]-v*A[i][k],last)
                assert not rem
        last=u
    return s*A[-1][-1]

def sub(M,I,J):
    return [[M[i][j] for j in J] for i in I]

def pf(A):
    @lru_cache(None)
    def f(I):
        if not I: return 1
        return sum((-1)**(k-1)*A[I[0]][I[k]]*f(I[1:k]+I[k+1:])
                   for k in range(1,len(I)) if A[I[0]][I[k]])
    return f

def diag(x):
    return [[w*int(i==j) for j in range(len(x))] for i,w in enumerate(x)]

def mul(A,B):
    BT=list(zip(*B))
    return [[sum(x*y for x,y in zip(r,c)) for c in BT] for r in A]

def cycle(order,w=None):
    n=len(order)
    A=[[0]*n for _ in range(n)]
    for i,v in enumerate(order):
        u=order[i-1]
        A[u][v]=w[i] if w else 1
        A[v][u]=-A[u][v]
    return A

def ker(A):
    f=pf(A)
    I=tuple(range(len(A)))
    return [(-1)**i*f(I[:i]+I[i+1:]) for i in I]

def trace_formula(A,B,X):
    n=len(A)
    m=n//2
    Q=mul(mul(A,X),B)
    L=mul(Q,list(zip(*X)))
    c=[1]
    tr=[0]
    powers=[diag([1]*n)]
    grad=[None]
    for d in range(1,m+1):
        Z=mul(L,powers[-1])
        powers.append(Z)
        tr.append(sum(Z[i][i] for i in range(n)))
        t,r=divmod(-sum(c[d-i]*tr[i] for i in range(1,d+1)),2*d)
        assert not r
        c.append(t)
        T=[[-sum(c[d-1-j]*powers[j][u][v] for j in range(d)) for v in range(n)]
           for u in range(n)]
        grad.append(mul(T,Q))
    return c,grad,L

def full(A,B,X):
    n=len(A)
    V=tuple(range(n))
    c,G,L=trace_formula(A,B,X)
    a,b=pf(A),pf(B)
    for d in range(1,n//2+1):
        Z=[[0]*n for _ in V]
        co=0
        sets=list(combinations(V,2*d))
        for I in sets:
            for J in sets:
                w=a(I)*b(J)
                if not w: continue
                co+=w*det(sub(X,I,J))
                for p,i in enumerate(I):
                    for q,j in enumerate(J):
                        Z[i][j]+=w*(-1)**(p+q)*det(sub(X,I[:p]+I[p+1:],J[:q]+J[q+1:]))
        assert c[d]==co and G[d]==Z
    U=mul(mul(X,B),list(zip(*X)))
    for z in range(-n//2,n//2+1):
        K=[[z*a for a in A[i]]+[int(i==j) for j in V] for i in V]
        K.extend([[-int(i==j) for j in V]+[-a for a in U[i]] for i in V])
        val=sum(t*z**i for i,t in enumerate(c))
        assert pf(K)(tuple(range(2*n)))==(-1)**(n*(n-1)//2)*val
        assert det([[int(i==j)-z*L[i][j] for j in V] for i in V])==val**2

def face(order,I):
    n=len(order)
    kept=[j for j,x in enumerate(order) if x not in I]
    return bool(kept) and all((b-a)%2 for a,b in zip(kept,kept[1:]+[n+kept[0]]))

def ridge(order,R):
    return tuple(i for i in range(len(order)) if i not in R and face(order,(*R,i)))

def checkdiag(A,B,x,orders):
    n=len(A)
    V=tuple(range(n))
    c,G,L=trace_formula(A,B,diag(x))
    f,g=pf(A),pf(B)
    alpha,beta=ker(A),ker(B)
    assert all(alpha) and all(beta)
    for d in range(1,n//2+1):
        M=[[0]*n for _ in V]
        for R in combinations(V,2*d-1):
            left={i:f((i,)+R) for i in V if i not in R}
            right={i:g((i,)+R) for i in V if i not in R}
            U=tuple(i for i in left if left[i])
            W=tuple(i for i in right if right[i])
            assert U==ridge(orders[0],R) and W==ridge(orders[1],R)
            assert len(U) in (0,2) and len(W) in (0,2)
            assert sum(alpha[i]*left[i] for i in U)==sum(beta[i]*right[i] for i in W)==0
            t=1
            for h in R: t*=x[h]
            for i in U:
                for j in W:
                    M[i][j]+=t*left[i]*right[j]
        assert M==G[d]
    return c,G

def circulant():
    D=13
    V=tuple(range(D))
    O=tuple(5*i%D for i in V)
    A,B=cycle(V),cycle(O)
    c,G=checkdiag(A,B,[1]*D,(V,O))
    minors=[det([row[1:] for row in H[1:]]) for H in G[1:]]
    assert all(minors) and all(not G[5][i][i] for i in V)
    assert all(t%13==0 for t in c[1:]) and abs(c[-1])==13
    a,b=pf(A),pf(B)
    pos,neg=[],[]
    for I in combinations(V,10):
        W=a(I)*b(I)
        if W:
            (pos if W>0 else neg).append(tuple(i for i in V if i not in I))
    assert len(pos)==len(neg)==13 and (0,1,2) in pos+neg
    left,right=set(),set()
    for j in range(D-1):
        R=tuple(i for i in V if (i-j)%D not in (0,1,4,5))
        u,v=ridge(V,R),ridge(O,R)
        assert set(u)=={j,(j+5)%D} and set(v)=={(j+1)%D,(j+4)%D}
        left.add(u)
        right.add(v)
    for tree in left,right:
        S={0}
        for _ in V:
            for u,v in tree:
                if u in S or v in S: S|={u,v}
        assert len(S)==D and len(tree)==D-1
    print('p=13:',c, 'cofactors',minors,'signed faces',pos[0],neg[0])
    checked=0
    for p in range(13,150,4):
        if any(p%j==0 for j in range(2,int(p**0.5)+1)): continue
        s=next(j for j in range(1,p//2+1) if j*j%p==p-1)
        a=1 if s%2 else next(k for k in range(1,p//2+1,2) if 2*k*s>p)
        b=min(a*s%p,(-a*s)%p)
        assert a%2==b%2==1 and 0<2*a<p and 0<2*b<p
        I=set(range(p))-{0,a,2*a}
        assert face(range(p),I) and face([j*s%p for j in range(p)],I)
        a,b=sorted((a,b))
        assert a<b
        R=set(range(p))-{0,a,b,a+b}
        assert set(ridge(range(p),R))=={a,b}
        assert set(ridge([j*s%p for j in range(p)],R))=={0,a+b}
        checked+=1
    print('family primes',checked)

if __name__=='__main__':
    rng=Random(120)
    count=0
    for n in [3,5,7]:
        V=tuple(range(n))
        for j in range({3:8,5:10,7:4}[n]):
            W=tuple(rng.sample(V,n))
            A,B=(cycle(o,[rng.randrange(1,9) for i in V]) for o in (V,W))
            X=[[rng.randint(-2,3) for i in V] for h in V]
            if j%3==0: X[0]=X[-1][:]
            full(A,B,X)
            checkdiag(A,B,[rng.randint(-2,2) for h in V],(V,W))
            count+=1
    print('full gradient and rank-one checks',count)
    circulant()

