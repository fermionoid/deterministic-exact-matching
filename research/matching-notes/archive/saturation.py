"""Experiment with inclusion-maximal NO bipartite patterns.
Each row represented by two bitmasks indexed with blue=0, red=1.
"""
from random import Random
from itertools import product
from collections import Counter

def bits(X):
    while X:
        b=X&-X
        yield b.bit_length()-1
        X-=b

def spectrum(C,i=-1,j=-1):
    T={1<<j if j>=0 else 0:1}
    for x,row in sorted(enumerate(C),key=lambda x:sum(y.bit_count() for y in x[1])):
        if x==i:continue
        U={}
        for m,v in T.items():
            for c,Y in enumerate(row):
                rem=Y&~m
                while rem:
                    b=rem&-rem
                    rem-=b
                    U[m|b]=U.get(m|b,0)|(v<<c)
        T=U
    return T.get((1<<len(C))-1,0)

def cycle(n):
    return tuple((1<<i,1<<((i+1)%n)) for i in range(n))

def missing(C):
    for i,row in enumerate(C):
        for j,c in product(range(len(C)),range(2)):
            if not row[c]>>j&1:
                yield i,j,c

def plus(C,i,j,c):
    return C[:i]+(tuple(u|((k==c)<<j) for k,u in enumerate(C[i])),)+C[i+1:]

def saturated(C,r):
    return not (spectrum(C)>>r&1) and all(spectrum(C,i,j)>>(r-c)&1 for i,j,c in missing(C))

def max_no(C,r,rng):
    assert not spectrum(C)>>r&1
    P=list(missing(C))
    rng.shuffle(P)
    for i,j,c in P:
        if not spectrum(C,i,j)>>(r-c)&1:
            C=plus(C,i,j,c)
    return C

def draw(C):
    return '\n'.join(''.join('.BRX'[((u>>j)&1)+2*((v>>j)&1)] for j in range(len(C))) for u,v in C)

def size(C):
    return sum(x.bit_count() for row in C for x in row)

def transpose(C):
    return tuple(tuple(sum(((R[c]>>i)&1)<<j for j,R in enumerate(C)) for c in (0,1)) for i in range(len(C)))

def stats(C):
    n=len(C)
    return (size(C),sum((x&y).bit_count() for x,y in C),min(sum(y.bit_count() for y in row) for row in C+transpose(C)),len(set(C)),len(set(transpose(C))),tuple(bits(spectrum(C))))

if __name__=='__main__':
    import sys
    rng=Random(2026)
    for n in range(4,int(sys.argv[1])+1):
        r=n//2
        L=[]
        for i in range(int(sys.argv[2])):
            C=max_no(cycle(n),r,rng)
            L.append((stats(C),C))
        a=sorted(L)
        print(n,r,len(set(h for h,C in a)),a[0][0],a[len(a)//2][0],a[-1][0])
        print(draw(a[0][1]),flush=True)


def closure(C,r):
    n=len(C)
    return tuple(tuple(sum((not (spectrum(C,i,j)>>(r-c)&1))<<j for j in range(n)) for c in range(2)) for i in range(n))

def valuation(C,E,r):
    """Minimum number of E-only entries in a solution."""
    states={(0,0):0}; n=len(C)
    for i in sorted(range(n),key=lambda i:sum(x.bit_count() for x in E[i])):
        nxt={}
        for (m,t),v in states.items():
            for c,Y in enumerate(E[i]):
                if t+c<=r:
                    for j in bits(Y&~m):
                        a=(m|1<<j,t+c)
                        x=v+(not C[i][c]>>j&1)
                        if x<nxt.get(a,n+1):nxt[a]=x
        states=nxt
    return states.get(((1<<n)-1,r))

def random_no(n,r,rng,den):
    C=cycle(n)
    P=list(missing(C))
    rng.shuffle(P)
    for i,j,c in P:
        if rng.random()<den and not spectrum(C,i,j)>>(r-c)&1:
            C=plus(C,i,j,c)
    return C

