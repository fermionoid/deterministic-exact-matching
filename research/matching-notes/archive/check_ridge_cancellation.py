"""Check the finite table, lifted permutations and modular certificates in ridge_cancellation.md."""
from pathlib import Path
from collections import Counter
from random import Random
import numpy as np

P = 1000003
assert all(P%i for i in range(2,1001))


def load_table():
    raw=Path(__file__).with_name("ridge_cancellation.md").read_text()
    E,phi,A,B=([int(x) for x in row.split(" = ")[1].split()] for row in
               raw.split("~~~text")[1].split("~~~")[0].strip().splitlines())
    return set(E),phi,A,B


def edges(T):
    return list(zip(T,T[1:]+T[:1]))


def lift(s):
    E,phi,A,B=load_table()
    def side(T,F):
        assert sorted(T) == list(range(30))
        advance={}
        fast=[]
        for u,v in edges(T):
            assert (u in F)!=(v in F)
            sign = 1 if u in F else -1
            h=(sign*(phi[v]-phi[u]))%36
            assert 1<=h<=9 and (h==9)==(max(u,v)<7)
            advance[u]=h*sign
            if h==9:
                fast.append((u,v,sign))
        assert sum(advance.values())==36
        walk=[]
        # Start after the slow edge T[1]--T[2], cut at the same base edge.
        pos=phi[T[2]]
        for v in (T[2:]+T[:2])*s:
            assert pos%36==phi[v]
            walk.append(30*((pos//36)%s)+v)
            pos+=advance[v]
        assert abs(advance[T[1]])!=9 and sorted(walk)==list(range(30*s))
        return walk
    L=side(A,E)
    R=side(B,set(range(30))-E)
    # Insert two paths per side, including the isolated anchor.
    d=4*(4*s+2)
    m=4*d
    p=30*s
    U,V=[],[]
    for i in range(m):
        u=p+1+2*i
        v=p+1+2*((i+1)%m)
        U.append(u+1)
        if i==0: U.extend(L)
        if i==d: U.append(p)
        U.append(u)
        V.append(v)
        if i==2*d: V.extend(R)
        if i==3*d: V.append(p)
        V.append(u+1)
    n=len(U)
    assert n==158*s+65 and sorted(U)==sorted(V)==list(range(n))
    assert not {tuple(sorted(e)) for e in edges(U)}&{tuple(sorted(e)) for e in edges(V)}
    signs={e:a for T in (U,V) for u,v in edges(T) for e,a in [((u,v),1),((v,u),-1)]}
    for h in range(s):
        for i,t in ((1,1),(4,-1)):
            path=[h*30+i0 for i0 in (0,i,i+1,i+2)] + [((h+1)%s)*30]
            a=1
            for e in zip(path,path[1:]):
                a*=signs[e]
            assert a==t
    return U,V


def gcd_degree(F,G):
    a=list(map(int,F))
    b=list(map(int,G))
    for v in (a,b):
        while v and not v[-1]:
            v.pop()
    while b:
        c=pow(b[-1], -1, P)
        while len(a)>=len(b):
            f=a[-1]*c%P
            off=len(a)-len(b)
            for h,z in enumerate(b):
                a[h+off]=(a[h+off]-f*z)%P
            while a and not a[-1]:a.pop()
        a,b=b,a
    return len(a)-1


def check(s,seed):
    U,V=lift(s)
    n=len(U)
    m=n//2
    rng=Random(seed)
    x=np.array([1 if i<30*s and i%30<7 else rng.randrange(1,1000)
                for i in range(n)],dtype=np.int64)
    def pos(T):
        idx=np.argsort(T)
        t=np.asarray(T)
        return t[(idx+1)%n],t[idx-1]
    a,b=pos(U)
    c,d=pos(V)
    Z=np.arange(n)
    F=[1]
    G=np.zeros((n,n),dtype=np.int64)
    diag=np.zeros((m+1,n),dtype=np.int64)
    for j in range(1,m+1):
        G*=x[:,None]
        G[Z,Z]-=F[-1]
        H=(G[c]-G[d])*x[:,None]
        G=(H[a]-H[b])%P
        diag[j]=G.diagonal()
        F.append(int(diag[j]@x)*pow(2*j,-1,P)%P)
    assert all(f==0 for f in F[1:2*s+1])
    assert bool(np.any(diag[2*s])) == (s==1)
    assert F[-1] and not gcd_degree(F,[j*f%P for j,f in enumerate(F) if j])
    for i,g in enumerate(diag.T):
        assert not gcd_degree(F,g),("derivative",s,i)
    for j in range(1,m+1):
        assert not gcd_degree(F,F[:j]),("initial sum",s,j)
    print("s D seed nonzero_coeffs top_mod_p diagonal_gcds rank_checks",
          s,n,seed,sum(bool(w) for w in F),F[-1],n,m,flush=True)


if __name__=="__main__":
    for s in range(1,21):lift(s)
    for s in (1,2,3,4):
        check(s,2000+s)
