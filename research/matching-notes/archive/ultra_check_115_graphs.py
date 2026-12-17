"""Independent enumeration. Graph data and sign-reversing partition test, no paper code."""
from collections import Counter,defaultdict
from itertools import combinations,product,permutations
from math import factorial,prod,inf
from functools import lru_cache
from random import Random

stats=Counter()
def subsets(A,r):
    for h in range(min(len(A),r)+1):yield from combinations(A,h)
def parts(V):
    if not V:yield ();return
    for S in subsets(V[1:],len(V)-1):
        T=tuple(x for x in V[1:] if x not in S)
        for P in parts(T):yield ((V[0],)+S,)+P

def inspect(n,E,full=False,show=False):
    stats["graphs"]+=1
    V=tuple(range(n))
    Adj=[[] for _ in V]
    for i,(u,v,c) in enumerate(E):
        Adj[u].append((i,v,c))
        Adj[v].append((i,u,c))
    def match(T):
        if not T:yield ();return
        x=min(T)
        for e,y,c in Adj[x]:
            if y in T:
                for S in match(T-{x,y}):yield (e,)+S
    allM=list(match(set(V)))
    def assignments(i,left):
        if i==n:yield ();return
        for e,y,c in Adj[i]:
            if y in left:
                for M in assignments(i+1,left-{y}):yield ((e,y,c),)+M
    A=list(assignments(0,set(V)))
    if not A:
        assert not allM
        return
    stats["covered"]+=1
    cost=lambda M:sum(w for _,_,w in M)
    levels=sorted(set(map(cost,A)))
    a=levels[0]
    g=levels[1]-a if len(levels)>1 else inf
    base={(i,j,e) for M in A if cost(M)==a for i,(e,j,w) in enumerate(M)}
    assert all((v,u,e) in base for u,v,e in base)
    B={e for i,j,e in base}
    Other=set(range(len(E)))-B
    forced=min((cost(M)-a for M in A if any(e in Other for e,_,_ in M)),default=inf)
    assert g==forced
    # Dual difference constraints from an optimum permutation.
    M=min(A,key=cost)
    rev={j:i for i,(_,j,w) in enumerate(M)}
    alpha=[0]*n
    for _ in V:
        for i in V:
            for _,j,w in Adj[i]:
                h=rev[j]
                alpha[i]=min(alpha[i],alpha[h]+w-M[h][2])
    beta=[M[rev[j]][2]-alpha[rev[j]] for j in V]
    pot=[x+y for x,y in zip(alpha,beta)]
    assert sum(pot)==a
    l=[2*w-pot[u]-pot[v] for u,v,w in E]
    assert all(s>=0 for s in l) and all(l[e]==0 for e in B)
    # Components in the double cover, row i and column n+i.
    comp=list(range(2*n))
    for u,v,e in base:
        i,j=comp[u],comp[n+v]
        comp=[i if x==j else x for x in comp]
    row=comp[:n]
    mirror={row[i]:comp[n+i] for i in V}
    assert all(mirror[row[i]]==comp[n+i] and mirror[comp[n+i]]==row[i] for i in V)
    nodes=[min(x,mirror[x]) for x in row]
    selfV={i for i in V if row[i]==mirror[row[i]]}
    U={h:frozenset(i for i in V if nodes[i]==h) for h in set(nodes)}
    D={(i,j):inf for i in mirror for j in mirror}
    for e in Other:
        u,v,_=E[e]
        for x,y in ((u,v),(v,u)):
            key=row[x],mirror[row[y]]
            D[key]=min(D[key],l[e])
    for k in mirror:
        for i in mirror:
            for j in mirror:D[i,j]=min(D[i,j],D[i,k]+D[k,j])
    assert min((D[i,i] for i in mirror),default=inf)==2*g
    expected=defaultdict(set)
    for m in allM:
        r=sum(E[e][2] for e in m)
        S=frozenset(set(m)-B)
        assert sum(l[e] for e in S)==2*r-a
        expected[r].add(S)
    if g==inf:
        assert all(2*r==a and sets=={frozenset()} for r,sets in expected.items())
        return
    stats["gap"]+=1
    @lru_cache(None)
    def can(W):
        if not W:return True
        v=min(W)
        return any(e in B and y in W and can(W-{v,y}) for e,y,_ in Adj[v])
    touch={e for e in Other if set(E[e][:2])&selfV}
    adj=sorted(Other-touch)
    for r in range(n//2+1):
        price=2*r-a
        if price<g:
            assert (not expected[r]) or (price==0 and expected[r]=={frozenset()})
            continue
        k=price//g
        b=2*(k+1)
        stats["targets"]+=1
        sol=set()
        count=0
        did=True
        for Z in subsets(sorted(touch),2*k+1):
            T=[i for e in Z for i in E[e][:2]]
            if len(set(T))!=len(T):continue
            if any(not can(U[h]-set(T)) for h in U if h==mirror[h]):continue
            R=sorted(set(T)-selfV)
            if len(R)%2:continue
            budget=price-sum(l[e] for e in Z)
            if budget<0:continue
            pairs=list(zip(R[::2],R[1::2]))
            assert len(pairs)<=k
            short=[e for e in adj if l[e]<=budget]
            edges=[(*E[e][:2],l[e]) for e in short]+[(x,y,2*g) for x,y in pairs]
            for S in subsets(short,len(short)):
                if sum(l[e] for e in S)!=budget:continue
                C=R+[v for e in S for v in E[e][:2]]
                if len(set(C))<len(C):continue
                if any(not can(U[h]-set(C)) for h in U if h!=mirror[h]):continue
                assert len(Z)<=2*k
                if len(Z)==2*k:stats["tight"]+=1
                sol.add(frozenset(Z+S))
            if full and len(edges)<=5:
                count+=walks(edges,len(short),U,row,mirror,nodes,can,budget,g,b)
            else:did=False
        assert sol==expected[r],(E,a,g,r,expected[r],sol)
        if did:
            assert count==len(sol),(E,a,g,r,count,sol)
            stats["walk targets"]+=1
    if show:print("n,a,g,projections",n,a,g,{r:len(s) for r,s in expected.items() if s})

def walks(G,m,U,row,mirror,nodes,can,budget,g,b):
    stats["walk calls"]+=1
    N=len(G)
    need=(1<<(N-m))-1
    L=[(e,x,y,w if e<m else 0,(1<<(e-m) if e>=m else 0))
       for e,(u,v,w) in enumerate(G) for x,y in ((u,v),(v,u))]
    def path(T,c,mask):
        if T and mirror[row[T[-1][2]]]==row[T[0][1]]:
            yield T,c,mask
        if len(T)==N:return
        for arc in L:
            e,x,y,w,a=arc
            if c+w>budget or a&mask:continue
            if T and mirror[row[T[-1][2]]]!=row[x]:continue
            yield from path(T+(arc,),c+w,mask|a)
    paths=list(path((),0,0))
    totals=Counter()
    def inversion(A):
        groups=defaultdict(list)
        for T in A:
            for i,e in enumerate(T):
                prev=T[i-1]
                h=nodes[e[1]]
                assert nodes[prev[2]]==h
                # Distinguish incidences even for a loop or a pair of parallel edges.
                out=(e[0],e[1]); inc=(prev[0],prev[2])
                groups[h].append((inc,out) if row[inc[1]]==h else (out,inc))
        valid=1
        for h,visits in groups.items():
            @lru_cache(None)
            def good(C):
                ends=[u for i in C for e,u in visits[i]]
                if len(ends)!=len(set(ends)) or not can(U[h]-set(ends)):return 0
                lhs=sorted(visits[i][0] for i in C)
                rhs=sorted(visits[i][1] for i in C)
                return int(sorted(visits[i] for i in C)==list(zip(lhs,rhs)))
            @lru_cache(None)
            def cumul(C):
                return sum((-1)**(len(P)-1)*factorial(len(P)-1)*prod(good(E) for E in P) for P in parts(C))
            pos=tuple(range(len(visits)))
            terms=[prod(cumul(E) for E in P) for P in parts(pos)]
            assert sum(terms)==good(pos)
            stats["cancellation"]+=int(min(terms)<0)
            valid*=sum(terms)
        return valid
    def collect(A,n,c,mask):
        if c==budget and mask==need:
            totals[tuple(map(len,A))]+=inversion(A)
        if len(A)==b:return
        for T,w,a in paths:
            if n+len(T)>N or c+w>budget or mask&a:continue
            if c+w+2*g*bin(mask|a).count("1")>2*b*g:continue
            collect(A+(T,),n+len(T),c+w,mask|a)
    collect((),0,0,0)
    by_t=Counter()
    for widths,val in totals.items():
        den=prod(2*w for w in widths)
        assert val%den==0
        by_t[len(widths)]+=val//den
    assert all(v%factorial(t)==0 for t,v in by_t.items())
    return sum(v//factorial(t) for t,v in by_t.items())

if __name__=="__main__":
    tri=[(0,1,0),(1,2,0),(2,0,0)]
    pair=tri+[(x+3,y+3,c) for x,y,c in tri]
    cyc=[(i,(i+1)%6,0) for i in range(6)]
    for n,E in [
        (6,pair+[(2,5,1)]),
        (10,pair+[(6,7,0),(8,9,0),(2,6,1),(7,9,1),(8,5,1)]),
        (6,cyc+[(0,2,1),(3,5,1)]),
        (6,cyc+[(0,2,1),(1,3,1)]),
        (4,[(0,1,0),(2,3,0),(0,1,1),(0,1,1),(2,3,1)])]:
        inspect(n,E,True,True)
    for T in product([-1,0,1],repeat=6):
        inspect(4,[(u,v,w) for (u,v),w in zip(combinations(range(4),2),T) if w!=-1],True)
    rng=Random(10227)
    for n in (5,6,7,8):
        for _ in range(175):
            E=[(v,u,rng.randrange(2)) for v,u in combinations(range(n),2) if rng.random()<0.45]
            if E and rng.randrange(2):E.append(rng.choice(E))
            inspect(n,E,True)
    print(stats)

