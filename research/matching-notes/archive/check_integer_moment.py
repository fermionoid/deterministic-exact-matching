"""Finite checks of the two-terminal substitutions. Only the standard library."""
from collections import Counter
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from verify_moment import psd

def series_product(a,b):
    t=Counter()
    for i,x in a.items():
        for j,y in b.items():t[i+j]+=x*y
    return +t

def add_shift(z,a,d,k=1):
    for i,x in a.items():z[i+d]+=k*x

def enumerate_polynomial(V,E):
    index={u:[] for u in V}
    for u,v,c in E:
        index[u].append((v,c))
        index[v].append((u,c))
    @lru_cache(None)
    def count(T):
        if not T:return Counter({0:1})
        u=min(T,key=lambda v:len(index[v]))
        z=Counter()
        for v,c in index[u]:
            if v in T:add_shift(z,count(T-{u,v}),c)
        return z
    return lambda U:count(V-U)

def dag(n):
    # vertex IDs in topological order
    assert n>=2
    arcs=[]
    tail=0
    for q in bin(n)[3:]:
        a=tail+1
        b=tail+2
        t=tail+3
        arcs.extend(((t,a),(t,b),(a,tail),(b,tail)))
        if q=='1':arcs.append((t,0))
        tail=t
    # right entrance 0, left exit 1
    def source(i):return 0 if i==tail else 2*i
    def target(j):return 1 if j==0 else 2*j+1
    E=[(source(i),target(j),0) for i,j in arcs]
    E.extend((source(i),target(i),0) for i in range(1,tail))
    return 2*tail,E

def pair(part):
    n,E=part
    return 2*n+2,E+[(i+n,j+n,c) for i,j,c in E]+[(1,2*n,0),(2*n,n,0),(n+1,2*n+1,0)]

def stack(part,num):
    n,E=part
    return n*num,[(i+n*k,j+n*k,c) for k in range(num) for i,j,c in E]+[(i-1,i,0) for i in range(n,n*num,n)]

square=(4,[(0,1,1),(0,3,0),(2,1,0),(2,3,0)])

def gadget(part,first=0,last=0):
    n,E=part
    V=frozenset(range(n))
    true=enumerate_polynomial(V,E)
    def coeff(I,l,r):
        S=frozenset(([0] if l else [])+([n-1] if r else []))
        if I&S:return {}
        y=Counter()
        add_shift(y,true(I|S),first*l+last*r)
        return y
    return coeff

def original():
    m=16
    V=frozenset(range(2*m))
    E=[(i,m+(i+d)%m,int(d in (1,5))) for i in range(m) for d in (0,2,1,5)]
    d={}
    for line in Path(__file__).with_name("moment_missing.txt").read_text().splitlines():
        a,*rest=line.split()
        if a=="scale":
            N=int(rest[0])
            continue
        k=tuple(map(int,a.split(','))) if a!='-' else ()
        s,q=map(int,rest)
        d.setdefault(k,Counter())[s]=q
    @lru_cache(None)
    def Z(U):
        if not U:return d[()]
        L=[i for i in U if i<m]
        R=[i-m for i in U if i>=m]
        if len(L)!=len(R):return {}
        k=min(tuple(sorted((x-a)%m for x in A)+sorted(m+(x-a)%m for x in B))
              for A,B in ((L,R),([-i for i in R],[-i for i in L])) for a in A)
        # Four-holes not containing any edge are not requested by these tests.
        if k not in d and len(k)==4:assert any(i in U and j in U for i,j,w in E)
        return d.get(k,{})
    return V,E,Z,N

def substitute(V,E,Z,e,part,first=0,last=0):
    u,v,w=e
    n,H=part
    f=gadget(part,first,last)
    P=f(frozenset(),0,0)
    assert f(frozenset(),1,1)=={i+w:q for i,q in P.items()}
    M=len(V)
    A=V|frozenset(range(M,M+n))
    F=[g for g in E if g!=e]+[(a+M,b+M,c) for a,b,c in H]+[(u,M,first),(M+n-1,v,last)]
    @lru_cache(None)
    def sub(U):
        W=U&V
        if U==W:return series_product(P,Z(W))
        I=frozenset(i-M for i in U-V)
        out=Counter()
        for l,r in [(0,0),(1,0),(0,1),(1,1)]:
            Q=f(I,l,r)
            if not Q:continue
            S=frozenset(([u] if l else [])+([v] if r else []))
            if S&W:continue
            B=Counter(Z(W|S))
            if not S and not W&{u,v}:
                add_shift(B,Z(W|{u,v}),w,-1)
            assert all(c>=0 for c in B.values())
            out+=series_product(Q,B)
        return out
    return A,F,sub

def check_equations(V,E,Z,matrices=True):
    events=0
    for k in (0,2):
        for T in combinations(sorted(V),k):
            U=frozenset(T)
            P=Counter(Z(U))
            degree={i:Counter() for i in V-U}
            cost=Counter()
            for i,j,w in E:
                if i in U or j in U:continue
                Q=Z(U|{i,j})
                add_shift(degree[i],Q,w)
                add_shift(degree[j],Q,w)
                if w:add_shift(cost,Q,w,w)
            assert all(A==P for A in degree.values())
            assert cost==Counter({i:i*x for i,x in P.items() if i})
            events+=len(degree)+1
    print(len(V),len(E),'polynomial equations',events,flush=True)
    if not matrices:return
    ranks={}
    for s in sorted(Z(frozenset())):
        H=[[0]*len(E) for e in E]
        for a,(i,j,c) in enumerate(E):
            T=frozenset((i,j))
            H[a][a]=Z(T).get(s-c,0)
            for b,(u,v,d) in enumerate(E[:a]):
                if u in T or v in T:continue
                H[a][b]=H[b][a]=Z(T|{u,v}).get(s-c-d,0)
        ranks[s]=psd(H)
    print('ranks',ranks,flush=True)

def main():
    for n in range(2,70):
        f=gadget(pair(dag(n)))
        for d in range(2):assert f(frozenset(),d,d)=={0:n}
    print('DAG count 2 through 69 checked',flush=True)
    V=frozenset(range(6))
    E=[(i,j,0 if i+j==3 else (i+j)%2) for i in range(3) for j in range(3,6)]
    true=enumerate_polynomial(V,E)
    for part in (pair(square),pair(dag(2))):
        A,F,W=substitute(V,E,true,E[0],part)
        direct=enumerate_polynomial(A,F)
        num=0
        for k in (0,2,4):
            for T in combinations(sorted(A),k):
                U=frozenset(T)
                assert W(U)==direct(U)
                num+=1
        print(len(A),'direct comparisons',num,flush=True)
    V,E,Z,N=original()
    for part in (pair(square),pair(dag(2))):
        A,F,W=substitute(V,E,Z,E[0],part)
        check_equations(A,F,W)
    for filename in ('moment_missing.txt','moment_extra.txt'):
        N=int(Path(__file__).with_name(filename).read_text().splitlines()[0].split()[1])
        n,H=stack(pair(dag(N)),5)
        assert {i for u,v,c in H for i in (u,v)}==set(range(n)) and len(set(H))==len(H)
        print(filename,'serial block',n,len(H),'bits',N.bit_length(),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('run with assertions')
    main()
