"""Brute force checks for interval_savings, including arbitrary integer costs."""
import itertools
from collections import Counter
from math import inf
from random import Random
from interval_savings import solve
from check_switch import tree, adjacent
from check_tree_cycle import all_pm

def direct(L,guard):
    # Enumerate all subtrees created by removing one vertex of the
    # crossing tree, and all genuine contiguous intervals on the circle.
    V = sorted(x for s,A in L for x in A[:2])
    if not V or any(u%2==v%2 for u,v in zip(V,V[1:]+V[:1])):return False
    if len(set(V))!=len(V) or sum(a[3] for s,a in L)%2!=1:return False
    mask = 0
    for _,a in L:
        if mask & a[4]:return False
        mask |= a[4]
    M = [tuple(sorted(A[:2])) for _,A in L]
    if not tree(M):return False
    E = adjacent(M)
    S = {i for i,(s,a) in enumerate(L) if s}
    if guard and not S:return False
    lam = -inf
    best = -inf
    for h,(a,b) in enumerate(M):
        B = []
        for q in sorted(E[h],key=lambda j:next(v for v in M[j] if a<v<b)):
            R = {q}
            for _ in M:
                for v in list(R):
                    R.update(E[v]-{h})
            B.append(R)
        for R,T in zip(B,B[1:]):
            if sum(L[i][1][3] for i in R|T)%2==1:
                z = sum(L[i][1][2] for i in R|T)
                lam = max(lam,z)
                if guard and h not in S and R|T<=S:
                    X = {v for j in S for v in M[j]}
                    for u in (a,b):
                        W = X|{u}
                        if sum((x in W)!=(y in W) for x,y in zip(V,V[1:]+V[:1]))==2:
                            best = max(best,z)
    return best==lam and lam>=0 if guard else lam<0

def brute(n,A,B,stats):
    guard = B is not None
    opts = [(0,a) for a in A]+[(1,b) for b in B or []]
    m = len(opts)
    val = inf
    def go(L,X,i):
        nonlocal val
        if i==m:
            if direct(L,guard):
                val = min(val,sum(a[2] for s,a in L))
            return
        go(L,X,i+1)
        u,v = opts[i][1][:2]
        if u not in X and v not in X:go(L+[opts[i]],X|{u,v},i+1)
    go([],set(),0)
    got = solve(n,A,B)
    assert (got[0] if got else inf)==val,(n,A,B,got,val)
    if got:
        L = [(s,(A,B)[s][i]) for s,i in got[1]]
        assert direct(L,guard) and sum(a[2] for s,a in L)==val
    stats['lists']+=1;stats['ok guarded' if guard else 'ok ordinary']+=bool(got)

def lists(rng,stats):
    for it in range(220):
        n = rng.randrange(1,8)*2
        A = []; B = [] if it%2 else None
        for _ in range(rng.randrange(1,12)):
            X = A if B is None or rng.randrange(2) else B
            u,v = rng.sample(range(n),2)
            r = rng.randrange(2) if B is None else rng.randrange(4) if X is B else 0
            X.append((u,v,rng.randrange(-5,9),rng.randrange(2),r))
        brute(n,A,B,stats)
    for k in range(3,8):
        for it in range(35):
            L = [(0,1)]
            for j in range(k-1):
                x = rng.randrange(2*j+2)
                def f(i):return i+(i>=x)+(i>x)
                L = [(f(u),f(v)) for u,v in L]+[(x,x+2)]
            A = [];B = []
            for u,v in L:
                for X in (A,B):
                    X.append((u,v,rng.randrange(-6,12),rng.randrange(2),0))
            brute(2*k,A,B,stats)
            if k<=5 and it<4:
                big = (1<<2000)+1
                A = [(x,y,z*big,p,m) for x,y,z,p,m in A]
                B = [(x,y,z*big,p,m) for x,y,z,p,m in B]
                brute(2*k+2**90,A,B,stats)

def case(n,k,rng):
    N = n+2*k
    F = [(n+2*j,n+2*j+1) for j in range(k)]
    E = [(x,(x+1)%n) for x in range(n)]+F
    E.extend((x,y) for x,y in itertools.combinations(range(N),2) if rng.random()<.25)
    # Prices come from tight odd cuts and arbitrary nonnegative reduced costs.
    cuts = []
    for _ in range(rng.randrange(5)):
        a = rng.randrange(n)
        R = {(a+i)%n for i in range(rng.randrange(1,n,2))}
        for f in F:
            if rng.randrange(2):R.update(f)
        cuts.append((R,rng.randrange(1,9)))
    def c(x,y):return sum(w for S,w in cuts if (x in S)^(y in S))
    pot = [0]*N
    for x in range(1,n):pot[x] = c(x-1,x)-pot[x-1]
    return [(u,v,c(u,v)-pot[u]-pot[v]+(rng.randrange(6) if j>=n+k else 0),
             rng.randrange(2) if j>=n+k else 0) for j,(u,v) in enumerate(E)]

def paths(n,k,E):
    adj = [[] for j in range(n+2*k)]
    for x,y,w,t in E[n+k:]:
        adj[x].append((y,w,t));adj[y].append((x,w,t))
    # Enumerate simple F-alternating paths by recursive extension.
    def go(x,u,w,t,b):
        for v,z,q in adj[u]:
            if v<n:
                if v>x:
                    yield x,v,w+z,t^q,b
            else:
                mask=1<<((v-n)//2)
                if not b&mask:
                    yield from go(x,v^1,w+z,t^q,b|mask)
    for x in range(n):
        yield from go(x,x,0,0,0)

def graph(n,k,E,stats):
    val = pure = inf
    for w,p,M in all_pm(n+2*k,E):
        assert w>=0
        stats['rows']+=1
        if p:
            val = min(val,w)
            if not any(j>=n and min(E[j][:2])<n for j in M):
                pure = min(pure,w)
    P = list(paths(n,k,E))
    def table(Z):
        U = {}; V = {}; L = []
        for a,b,w,t,r in P:
            if not r&Z:
                U[a,b] = min(U.get((a,b),inf),w)
                V[a,b,t] = min(V.get((a,b,t),inf),w)
            if r&~Z==0:L.append((a,b,w,t,r))
        A = [(a,b,w,t,0) for (a,b,t),w in V.items() if w==U[a,b]]
        extra = [(a,b,w,t,1) for (a,b,t),w in V.items() if w!=U[a,b]]
        return A,extra,L
    def value(z):return z[0] if z is not None else inf
    A,B,_ = table(0)
    neg = value(solve(n,A+B))
    pos = inf
    for Z in range(1<<k):
        D,_,L = table(Z)
        pos = min(pos,value(solve(n,D,L)))
    assert min(neg,pos,pure)==val,(n,k,E,neg,pos,pure,val)
    stats['graphs']+=1
    stats['pos essential']+=pos<min(neg,pure)
    stats['neg essential']+=neg<min(pos,pure)
    stats['only via exception']+=neg<min(pos,pure) and neg<value(solve(n,A))
    stats['negative costs']+=any(w<0 for _,_,w,_ in E)
    stats['pure essential']+=pure<min(pos,neg)
    stats['no']+=val==inf

if __name__=='__main__':
    rng = Random(714)
    stats=Counter()
    lists(rng,stats)
    print(stats,flush=True)
    for n in [4,6,8,10]:
        for k in range(4):
            for i in range(14):
                graph(n,k,case(n,k,rng),stats)
    print(stats,flush=True)
