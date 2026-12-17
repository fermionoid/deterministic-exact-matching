"""Round 85. Matchings on vertex masks and exact Gaussian-integer arithmetic."""
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import defaultdict,Counter
from math import factorial
from random import Random


def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c


def conj(x):return x[0],-x[1]
def mod(x):return x[0]**2+x[1]**2
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[0],-x[1]


def signed(n,E):
    # Give the Pfaffian sign by the number of crossing chords at the end.
    adj=[[] for _ in range(n)]
    for k,(a,b,c) in enumerate(E):
        assert 0<=a<b<n and c in (0,1)
        adj[a].append((k,b,c))
    @lru_cache(None)
    def pm(S):
        if not S:return [(0,0)]
        l=S&-S
        L=[]
        for k,b,c in adj[l.bit_length()-1]:
            if S>>b&1:
                L.extend((ids|(1<<k),r+c) for ids,r in pm(S^l^(1<<b)))
        return L
    def phase(M):
        items=[(a,b) for k,(a,b,_) in enumerate(E) if M>>k&1]
        return (-1)**sum(a<c<b<d for a,b in items for c,d in items)
    return pm,phase


def identity(n,E,r,X,stats):
    pm,phase=signed(n,E)
    d=len(X)
    full=(1<<n)-1
    F=[M for M,t in pm(full) if t==r]
    @lru_cache(None)
    def z(i,M):
        out=(1,0)
        while M:
            k=M&-M
            out=mul(out,X[i][k.bit_length()-1])
            M-=k
        return out
    signs={}
    A=defaultdict(lambda:(0,0))
    mult=Counter()
    for M,N in product(F,repeat=2):
        D=M^N,M&N
        mult[D]+=1
        s=phase(M)*phase(N)
        assert signs.setdefault(D,s)==s
        for i in range(d):
            w=mul(z(i,M),conj(z(i,N)))
            A[D]=add(A[D],w if s==1 else neg(w))
    assert all(w[1]==0 for w in A.values())
    lhs=sum((1<<D[1].bit_count())*mod(w) for D,w in A.items())
    @lru_cache(None)
    def uv(S,t,i,j,star):
        v=(0,0)
        for M,count in pm(S):
            if count==t:
                b=z(j,M)
                v=add(v,mul(z(i,M),conj(b) if star else b))
        return mod(v)
    rhs=wrong=0
    for S in range(1<<n):
        if S.bit_count()%2:continue
        for t in range(r+1):
            for i,j in product(range(d),repeat=2):
                rhs+=uv(S,t,i,j,False)*uv(full^S,r-t,i,j,True)
                wrong+=uv(S,t,i,j,True)*uv(full^S,r-t,i,j,True)
    lo=sum(sum(mod(z(i,M)) for M in F)**2 for i in range(d))
    assert lhs==rhs>=lo,(n,E,r,X,lhs,rhs,lo)
    stats["cases"]+=1
    stats["nonempty"]+=bool(F)
    stats["negative coefficient"]+=any(w[0]<0 for w in A.values())
    stats["wrong V,V"]+=wrong!=lhs
    stats["nonpower of two"]+=any(v&(v-1)!=0 for v in mult.values())
    return lhs,lo,wrong,max(mult.values(),default=0),dict(A)


def run_graphs():
    stats=Counter()
    rng=Random(8501)
    for code in product((-1,0,1),repeat=6):
        E=[(a,b,c) for (a,b),c in zip(combinations(range(4),2),code) if c!=-1]
        X=[[(rng.randrange(-2,3),rng.randrange(-2,3)) for e in E] for _ in range(2)]
        for r in range(3):identity(4,E,r,X,stats)
    for n in (2,6,8,10):
        for trial in range(10):
            E=[(a,b,rng.randrange(2)) for a,b in combinations(range(n),2) if rng.random()<.49]
            if E and trial%2==0:E.append(E[0])
            X=[[(rng.randrange(-1,2),rng.randrange(-1,2)) for e in E] for _ in range(2)]
            for r in range(n//2+1):identity(n,E,r,X,stats)
    # Four parallel-pair blocks. Splitting a bichromatic pair contributes
    # either 0 or 1 red in the first matching. All four split -> six options.
    E=[(i,i+1,c) for i in range(0,8,2) for c in (0,1)]
    X=[[(1,0) for _ in E]]
    print("four parallel pairs",identity(8,E,2,X,stats)[:4])
    # Two disjoint K22's, both with one red edge. In the exact layer 1,
    # the all-single-edge superposition has only two legal orientations.
    E=[(a+k,b+k,int(a==0 and b==2)) for k in (0,4)
       for a,b in product((0,1),(2,3))]
    X=[[(1,0) for _ in E]]
    print("two squares",identity(8,E,1,X,stats)[:4])
    # The V,V typo is already false on a single square with one i entry.
    E=[(0,2,0),(0,3,0),(1,2,0),(1,3,0)]
    print("one imaginary edge",identity(4,E,0,[[(0,1)]+[(1,0)]*3],stats)[:4])
    print(dict(stats))


def permanent_test():
    rng=Random(8502)
    tests=0
    for n in range(1,8):
        perms=[(p,(-1)**sum(a>b for j,a in enumerate(p) for b in p[j+1:]))
               for p in permutations(range(n))]
        for k in range(40):
            X=[[ (rng.randint(-2,2),rng.randint(-2,2)) if rng.random()>.16 else (0,0)
                  for j in range(n)] for i in range(n)]
            if k==0 and n in (1,2,4):
                X=[[((-1)**((i&j).bit_count()),0) for j in range(n)] for i in range(n)]
            det=(0,0)
            per=peak=0
            for p,s in perms:
                z=(s,0)
                for i,j in enumerate(p):z=mul(z,X[i][j])
                per+=mod(z)
                peak=max(peak,mod(z))
                det=add(det,z)
            assert factorial(n)*mod(det)<=n**n*per<=factorial(n)*n**n*peak
            if k==0 and n in (1,2,4):assert factorial(n)*mod(det)==n**n*per
            tests+=1
    print("det/per matrices",tests)


if __name__=="__main__":
    run_graphs()
    permanent_test()

