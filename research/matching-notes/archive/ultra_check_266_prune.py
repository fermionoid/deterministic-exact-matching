"""Independent finite checks of porosity_core.md, without the mainline code."""
from itertools import combinations
from functools import lru_cache
from collections import Counter
from random import Random

def bits(x):
    while x:
        y=x&-x
        yield y.bit_length()-1
        x-=y

def subs(x):
    V=x
    while x:
        yield x
        x=(x-1)&V

def regular(n,d):
    M=[[0]*n for _ in range(n)]
    left=[d]*n
    def assign(i,j):
        if i==n:
            yield tuple(tuple(r) for r in M)
            return
        if not left[i]:
            yield from assign(i+1,i+2)
            return
        if j>=n:return
        x=left[i] if j==n-1 else 0
        for c in range(x,min(left[i],left[j])+1):
            left[i]-=c
            left[j]-=c
            M[i][j]=M[j][i]=c
            yield from assign(i,j+1)
            left[i]+=c
            left[j]+=c
            M[i][j]=M[j][i]=0
    yield from assign(0,1)

def partitions(B,n):
    if not B:
        yield ()
        return
    pivot=B&-B
    for C in subs(B):
        if C&pivot and C.bit_count()%2 and C.bit_count()<=n//2:
            for z in partitions(B^C,n):yield (C,)+z

def perfect(M,V):
    if not V:
        yield ()
        return
    i=next(bits(V))
    for j in bits(V^(1<<i)):
        if M[i][j]:
            for x in perfect(M,V^(1<<i)^(1<<j)):
                yield ((i,j),)+x

def examine(M,stats,seeded,force_test=False):
    n=len(M)
    d=sum(M[0])
    assert all(sum(row)==d for row in M)
    full=(1<<n)-1
    impl=list(perfect(M,full))
    if not impl:return
    @lru_cache(None)
    def e(S,T):
        return sum(M[i][j] for i in bits(S) for j in bits(T))
    def cut(S,V=full):return e(S,V^S)
    if not all(2*cut(S)>=min(S.bit_count(),n-S.bit_count()) for S in subs(full)):return
    strict=all(cut(S)>d for S in subs(full) if 3<=S.bit_count()<=n-3 and S.bit_count()%2)
    if not strict and not force_test:return
    stats['eligible graphs']+=1
    adj=[sum(1<<j for j in range(n) if M[i][j]) for i in range(n)]
    parts={}
    for B in subs(full):
        nbr=0
        for i in bits(B):nbr|=adj[i]
        parts[B]=[(P,nbr&~B) for P in partitions(B,n) if all(not e(C,B^C) for C in P)]
    def inspect(X):
        mate=[0]*n
        for i,j in X:mate[i]=1<<j;mate[j]=1<<i
        def close(B):return B|sum(mate[i] for i in bits(B))
        def check(V,Z0,AA,BB,K,removed):
            stats['prefixes']+=1
            z=full^V
            f=removed.bit_count()
            m=Z0.bit_count()
            extra=z^Z0
            E=(d*(100*d*f+m)+m) # in units 1/(100d)
            assert not (V&Z0 or removed&Z0)
            assert 100*d*extra.bit_count()<=100*d*f+m
            assert 100*d*e(BB,full^(AA|BB))<=E
            assert 100*d*(d*K-e(AA,BB))<=E
            assert 100*d*e(AA,full^BB)<=d*m+E
            assert 100*d*cut(Z0)<=2*E+d*m
            if 4*m<=3*n:assert m<18*d*f or not(m or f)
            small=set()
            for U in subs(V):
                if 2*U.bit_count()<=n and 100*d*cut(U,V)<U.bit_count():
                    small.add((U,0,0,0))
            bad=[]
            for B in subs(V):
                for P,N in parts[B]:
                    A=N&V
                    W=A|B
                    k=len(P)
                    r=A.bit_count()-k
                    R=e(A,V^B)
                    assert r>=0 and (close(W)^W).bit_count()<=r
                    if 2*W.bit_count()<=n:
                        if 100*d*r<W.bit_count():small.add((W,A,B,k))
                        else:assert 200*d*d*r>=R
                    elif 200*d*d*r<R:bad.append((A,B,P,r,R))
            if small:
                for W,A,B,k in small:
                    stats['delete W' if A else 'delete U']+=1
                    check(V^close(W),Z0|W,AA|A,BB|B,K+k,removed)
                return
            for A,B,P,r,R in bad:
                stats['large violations']+=1
                if force_test:
                    assert not strict and not f and r==0 and R>0
                    return True
                b=z.bit_count()
                s=sum(C.bit_count() for C in P if C.bit_count()>1)
                assert 4*d*R<=4*d*(d*r+d*b)-s
                assert R<=2*d*b and s<=8*d*d*b
                assert n-(A|B).bit_count()<=6*d*b
                b0=close(full^(A|B) | sum(C for C in P if C.bit_count()>1) |
                         sum(1<<i for i in bits(A) if adj[i]&A))
                assert b0.bit_count()<=40*d*d*b
                L=A&~b0
                T=B&~b0
                assert not e(L,L) and not e(T,T) and close(L)==L|T
                for H in [L,T]:
                    for S in subs(H):
                        lift=close(S)
                        a=e(S,(L|T)^lift)
                        b1=e(lift^S,(L|T)^lift)
                        assert abs(a-b1)<=d*b0.bit_count()
                        assert 2*(min(a,b1)+d*b0.bit_count())>=min(S.bit_count(),n//2-S.bit_count())
                        stats['directed cuts']+=1
            if force_test:return False
        if force_test:
            assert check(full,0,0,0,0,0)
        else:
            check(full,0,0,0,0,0)
            if seeded:
                for U in subs(full):
                    if close(U)==U and U!=full:check(full^U,0,0,0,0,U)
    inspect(impl[0])

def directed():
    # This local counterexample ignores the original size hypotheses.
    A=set(range(33))
    D={(33,0),(0,33),(1,34),(34,33)}|{(i,(i+1)%33) for i in A}
    V=set(range(66))
    C={33}
    def out(S,T):return sum(i in S and j in T-S for i,j in D)
    def inc(S,T):return out(T-S,T)
    assert inc(A,V)==1 and inc(A,V)*32<len(A) and len(A)*2<=len(V)
    assert out(C,V-A)==0 and len(C)*2<=len(V-A)
    assert out(C,V)==inc(A,V)==1
    assert (out(C,V)+inc(A,V))*32>len(C|A)

if __name__=='__main__':
    stats=Counter()
    for n in (2,4,6):
        for d in range(1,6):
            for M in regular(n,d):
                stats['regular']+=1
                examine(M,stats,True)
        print(n,stats,flush=True)
    rng=Random(266)
    for _ in range(400):
        n=8
        M=[[0]*n for _ in range(n)]
        for i in range(rng.randrange(3,8)):
            p=list(range(n))
            rng.shuffle(p)
            for v,w in zip(p[::2],p[1::2]):M[v][w]+=1;M[w][v]+=1
        examine(M,stats,True)
    print("with sampled order 8",stats,flush=True)
    M=[[0]*6 for _ in range(6)]
    for i,j,d in [(0,1,1),(0,2,1),(1,2,4),(3,4,1),(3,5,1),(4,5,4),(0,3,3)]:
        M[i][j]=M[j][i]=d
    examine(M,Counter(),False,True)
    directed()
    print("boundary checks passed")
