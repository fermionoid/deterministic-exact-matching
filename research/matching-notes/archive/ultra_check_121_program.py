"""Independent checks on the paired_ridges public interface and helpers."""
from itertools import combinations,permutations
from collections import Counter
from random import Random
from math import prod
from fractions import Fraction
import paired_ridges as f

rng=Random(121)
stats=Counter()

def det(W):
    n=len(W)
    A=[list(map(Fraction,row)) for row in W]
    val=1
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None: return 0
        if j!=i:
            val=-val
            A[i],A[j]=A[j],A[i]
        val*=A[i][i]
        for j in range(i+1,n):
            w=A[j][i]/A[i][i]
            for k in range(i,n): A[j][k]-=w*A[i][k]
    return val

def polynomial_gcd(a,b):
    a=list(map(Fraction,a));b=list(map(Fraction,b))
    while True:
        while b and not b[-1]: b.pop()
        if not b: return len(a)-1
        while len(a)>=len(b):
            w=a[-1]/b[-1]
            for j in range(1,len(b)+1): a[-j]-=w*b[-j]
            while a and not a[-1]: a.pop()
        a,b=b,a

def inversions(word):
    return (-1)**sum(i>j for p,i in enumerate(word) for j in word[p+1:])

def pfminor(L,M,I):
    # For a proper subset, start immediately after a missing point.
    k=next(k for k,v in enumerate(L) if v not in I)
    R=L[k+1:]+L[:k]
    pairs=[]
    pending=None
    for v in R:
        if v not in I:
            if pending is not None: return 0
        elif pending is None: pending=v
        else:
            pairs.append((pending,v))
            pending=None
    if pending is not None:return 0
    return inversions(tuple(x for p in pairs for x in p))*prod(M[i][j] for i,j in pairs)

def direct(U,V,A,B,x):
    n=len(U)
    m=n//2
    table=[{},{}]
    for d in range(1,m+1):
        for I in combinations(U,2*d):
            table[0][I]=pfminor(U,A,I)
            table[1][I]=pfminor(V,B,I)
    c=[1]+[0]*m
    G=[[[0]*n for _ in U] for _ in range(m)]
    for I,p in table[0].items(): c[len(I)//2]+=p*table[1][I]*prod(x[j] for j in I)
    for d in range(1,m+1):
        for R in combinations(U,2*d-1):
            columns=[]
            for T in table:
                y={}
                for i in U:
                    if i in R: continue
                    val=T[tuple(sorted(R+(i,)))]
                    if val:y[i]=val*(-1)**sum(j<i for j in R)
                assert len(y) in (0,2)
                columns.append(y)
            t=prod(x[j] for j in R)
            for i,a in columns[0].items():
                for j,b in columns[1].items():
                    G[d-1][i][j]+=t*a*b
    return c,G,table

def acyclic(n,edges):
    parent=list(range(n))
    for x,y in edges:
        if parent[x]==parent[y]: return False
        u,v=parent[x],parent[y]
        parent=[u if j==v else j for j in parent]
    return True

def check(V,pivot,trees=True):
    n=len(V)
    U=tuple(range(n))
    M=f.Pencil(iter(V),pivot)
    stats['orders']+=1
    stats['shifted']+=int(bool(M.shifts))
    stats['final shifted']+=int(bool(M.delta))
    assert min(M.x)>0
    for L,T,h in [(U,M.A,M.alpha),(V,M.B,M.beta)]:
        assert all(T[v][L[(j+1)%n]]>0 for j,v in enumerate(L))
        assert all(sum(a*b for a,b in zip(r,h))==0 for r in T) and min(h)>0
    c,G,T=direct(U,V,M.A,M.B,M.x)
    assert M.P==c and G==M.G
    for d,Z in enumerate(G,1):
        assert det([r[1:] for r in Z[1:]])!=0
        stats['ranks']+=1
        S=M.diagonal(d)
        assert (S is not None)==any(Z[i][i] for i in U)
        if S is not None:
            assert len(S)==len(set(S))==2*d and T[0][S] and T[1][S]
            stats['diagonal yes']+=1
        if not trees: continue
        rows=M.trees(d)
        assert len(rows)==len({R for R,a,b in rows})==n-1
        for h in [0,1]:
            assert acyclic(n,[r[h+1] for r in rows])
            for r in rows:
                R=r[0]
                assert len(R)==len(set(R))==2*d-1 and r[h+1]==tuple(
                    i for i in U if i not in R and T[h][tuple(sorted((*R,i)))])
        stats['tree pairs']+=1
    # Ensure the zero-coordinate recursion also represents the general gradient.
    x=[rng.choice([-3,0,0,1,4]) for i in U]
    a,b,_=direct(U,V,M.A,M.B,x)
    assert f.compute(M.A,M.B,x,M.m)==(a,b)

def intersection():
    for _ in range(400):
        n=rng.randint(3,8)
        rows=[(j,tuple(rng.sample(range(n),2)),tuple(rng.sample(range(n),2)))
               for j in range(rng.randint(0,10))]
        I=set()
        cert=f.extend(n,rows,I)
        def valid(J):
            return all(acyclic(n,[rows[j][k] for j in J]) for k in (1,2))
        assert valid(I)
        assert not any(valid(J) for J in combinations(range(len(rows)),len(I)+1))
        if cert is None: assert len(I)==n-1
        else:
            X,Y=cert
            assert 2*n-len(X)-len(Y)==len(I)
            for j,e,g in rows:
                assert any(set(e)<=set(S) for S in X) or any(set(g)<=set(S) for S in Y)
        stats['intersection tests']+=1

if __name__=='__main__':
    for V in ((),(0,1),(0,1,2,3),(1,0,1),(0,1,3)):
        try: f.solve(V)
        except ValueError: pass
        else: raise AssertionError(V)
    for n in (3,5,7):
        for j,tail in enumerate(permutations(range(1,n))):
            if tail[0]<tail[-1]:
                check((0,)+tail,j%n)
    for n in (9,11):
        for j in range(8):
            check(tuple(rng.sample(range(n),n)),j%n)
    for W in [(0,1,3,7,4,5,2,6,8),(0,1,4,5,2,7,3,6,8)]:
        M=f.Pencil(W)
        print('branch',W,M.shifts,M.delta,M.x,M.P)
        check(W,0)
        assert f.solve(W)==[M.trees(d) for d in range(1,5)]
    for j in range(500):
        a=[rng.randrange(-100,101) for _ in range(rng.randrange(10))]+[rng.choice([-1,1,7])]
        b=[rng.randrange(-10,11) for _ in range(rng.randrange(10))]+[0]*rng.randrange(4)
        assert f.shared_degree(a,b)==polynomial_gcd(a,b)
        stats['gcd checks']+=1
    # If P is not trimmed, the zero-Q shortcut counts *nominal* degree.
    print('padded P, zero Q',f.shared_degree([1,0,0],[0]))
    intersection()
    print(dict(stats))

