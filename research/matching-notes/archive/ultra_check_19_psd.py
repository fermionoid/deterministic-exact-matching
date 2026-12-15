"""Exact PSD and normalization tests, independently expanding the four files.
No imports from other scripts. All matrix entries have the denominator cleared.
"""
from itertools import combinations
from pathlib import Path
from math import gcd,isqrt

if not __debug__:
    raise RuntimeError('Run without -O')
ROOT=Path(__file__).resolve().parent
P=1000003
assert all(P%j for j in range(2,isqrt(P)+1))


def read(m,file):
    lines=(ROOT/file).read_text(encoding='ascii').splitlines()
    D=int(lines.pop(0).split()[1]) if lines[0].startswith('scale ') else 10**33
    values={}
    for line in lines:
        word,t,u=line.split()
        X=[] if word=='-' else list(map(int,word.split(',')))
        t,u=int(t),int(u)
        orbit=set()
        for a in range(m):
            f=tuple(sorted((v//m)*m+(v+a)%m for v in X))
            g=tuple(sorted((1-v//m)*m+(a-v)%m for v in X))
            orbit.update([f,g])
        assert tuple(X)==min(orbit)
        for U in orbit:
            row=values.setdefault(U,{})
            assert t not in row and u>0
            row[t]=u
    return D,values


def edges(m,s):
    # A different order than the first script. Each edge is (left, right, red).
    return [(i,m+(i+d)%m,int(d%2)) for d in [2,s,0,1] for i in reversed(range(m))]


def from_file(m,E,values):
    n=len(E)
    mats=[[[0]*n for _ in range(n)] for t in range(m+1)]
    for i,(a,b,c) in enumerate(E):
        for t,v in values.get((a,b),{}).items():
            mats[t+c][i][i]=v
        for j in range(i):
            d,e,f=E[j]
            if a==d or b==e:
                continue
            U=(min(a,d),max(a,d),min(b,e),max(b,e))
            for t,v in values.get(U,{}).items():
                mats[t+c+f][i][j]=mats[t+c+f][j][i]=v
    return [values[()].get(t,0) for t in range(m+1)],mats


def rank_mod(A):
    rows=[list(r) for r in A]
    i=0
    for j in range(len(A[0])):
        p=next((k for k in range(i,len(A)) if rows[k][j]%P),None)
        if p is None:
            continue
        rows[i],rows[p]=rows[p],rows[i]
        inv=pow(rows[i][j],-1,P)
        pivot=[v*inv%P for v in rows[i]]
        for k in range(i+1,len(A)):
            a=rows[k][j]%P
            if a:
                rows[k]=[(x-a*y)%P for x,y in zip(rows[k],pivot)]
        i+=1
        if i==len(rows):
            break
    return i


def squares(G):
    # Primitive integer matrices, no previous-pivot denominator. Every positive
    # step S -> T gives a*S=u*u^T + g*T for a>0, g>0. Reverse all identities.
    n=len(G)
    assert all(G[i][j]==G[j][i] for i in range(n) for j in range(i))
    S=[row[:] for row in G]
    active=list(range(n))
    history=[]
    bits=0
    while active:
        for j in active:
            assert S[j][j]>=0,('negative diagonal',len(history),j)
            assert S[j][j] or not any(S[j]),('zero diagonal',len(history),j)
        active=[i for i in active if S[i][i]]
        if not active:
            break
        j=max(active,key=lambda i:(S[i][i],i))
        u=S[j][:]
        a=u[j]
        assert a>0
        active.remove(j)
        T=[[0]*n for _ in range(n)]
        g=0
        for ii,i in enumerate(active):
            for k in active[:ii+1]:
                v=a*S[i][k]-u[i]*u[k]
                T[i][k]=T[k][i]=v
                g=gcd(g,v)
                bits=max(bits,v.bit_length())
        g=g or 1
        if g!=1:
            for ii,i in enumerate(active):
                for k in active[:ii+1]:
                    v,r=divmod(T[i][k],g)
                    assert r==0
                    T[i][k]=T[k][i]=v
        history.append((j,a,g,u))
        S=T
    assert not any(any(row) for row in S)
    previous=set()
    for j,a,g,u in history:
        assert a>0 and g>0 and u[j]==a and all(u[i]==0 for i in previous)
        previous.add(j)
    for j,a,g,u in reversed(history):
        for i in range(n):
            for k in range(i+1):
                value,r=divmod(u[i]*u[k]+g*S[i][k],a)
                assert r==0
                S[i][k]=S[k][i]=value
    assert S==G
    return len(history),bits


def identity(E,m,t,z,G):
    n=len(E)
    d=[G[i][i] for i in range(n)]
    assert sum(d)==m*z
    for v in range(2*m):
        J=[j for j,(a,b,c) in enumerate(E) if v in (a,b)]
        assert sum(d[j] for j in J)==z
        assert all(sum(row[j] for j in J)==d[i] for i,row in enumerate(G))
    assert all(sum(row[j]*c for j,(_,_,c) in enumerate(E))==t*d[i] for i,row in enumerate(G))
    if z==0:
        assert not any(any(row) for row in G)
        return 0,0
    # Two extra matrices: affine moment with constant, covariance numerator.
    A=[[z]+d]+[[v]+row for v,row in zip(d,G)]
    V=[[z*h-d[i]*d[j] for j,h in enumerate(row)] for i,row in enumerate(G)]
    return rank_mod(A),rank_mod(V)


def old(m,s,file,t,eta,ref):
    E=edges(m,s)
    D,V=read(m,file)
    z,M=from_file(m,E,V)
    G=M[t]
    v=[eta**a if (b-a)%m==0 else -eta**a if (b-a)%m==2 else 0 for a,b,c in E]
    diag=sum(v[i]**2*G[i][i] for i in range(len(E)))
    off=sum(v[i]*v[j]*G[i][j] for i,j in combinations(range(len(E)),2))
    assert diag+2*off==ref<0
    assert sum(a*b*h for a,row in zip(v,G) for b,h in zip(v,row))==ref
    if m==18:
        assert t%2==1
    print('old',file,'diag',diag,'upper off',off,'signed total',ref,'denominator',D,flush=True)


def main():
    old(16,5,'hole_count_missing.txt',4,-1,-103629606167931319045324800)
    old(18,7,'hole_count_extra.txt',5,1,-780435745855548756557771489195354400)
    for m,s,file in [(16,5,'moment_missing.txt'),(20,9,'moment_extra.txt')]:
        E=edges(m,s)
        D,V=read(m,file)
        Z,M=from_file(m,E,V)
        signature=[]
        peaks=[]
        for t,(z,G) in enumerate(zip(Z,M)):
            r,bits=squares(G)
            affine,cov=identity(E,m,t,z,G)
            assert r==rank_mod(G)==affine
            assert cov==max(0,r-1)
            assert r<=2*m+1
            signature.append(r)
            peaks.append(bits)
        print('new',file,'ranks',signature,'peak residual bits',peaks,flush=True)
        if m==16:
            assert signature[::2]==[3,33,33,33,0,33,33,30,5] and not any(signature[1::2])
            assert Z[8]==0
        else:
            assert signature==[41 if i in (5,7,9,11,13) else 0 for i in range(m+1)]
            assert Z[9]==10*D


if __name__=='__main__':
    main()
