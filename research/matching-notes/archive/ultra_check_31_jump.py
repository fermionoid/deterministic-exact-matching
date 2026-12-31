"""Independent matching oracle and exact/relaxed jump models, edge indices 0-based."""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

def oracle(n, E):
    """All near matchings, giving each as a set of chord IDs (path rest unique)."""
    paths = [(i,i+1,1-i%2) for i in range(2*n)]
    edges = paths + E
    @lru_cache(None)
    def solve(V):
        if not V: return ((0,()),)
        u = (V & -V).bit_length()-1
        result=[]
        for i,(a,b,c) in enumerate(edges):
            if u!=a or not V>>b&1: continue
            for t,T in solve(V^(1<<a)^(1<<b)):
                result.append((t+c,T+((i-2*n,) if i>=2*n else ())))
        return result
    targets=defaultdict(list)
    for h in range(2*n+1):
        for t,T in solve(((1<<(2*n+1))-1)^(1<<h)):
            targets[h,t].append(frozenset(T))
    return targets

def bounds(n,P):
    L=max((e//2+1 for e in P if not e%2),default=0)
    R=min((e//2 for e in P if e%2),default=n)
    return L,R

def tips(n,L,R):
    return frozenset(([2*L-2] if L else [])+([2*R+1] if R<n else []))

def incident(P,u):
    return u in P or u-1 in P

def bits(a,b):
    return frozenset(range(a,b,2))

def direct(h,t,L,R):
    z=min(R,max(L,t))
    if h%2:return -1 if h<2*z else 1
    if h==2*z:return 1 if t>z else -1
    return 1 if h<2*z else -1

def terminal(h,t,L,R):
    return h==2*t and L<=t<=R

def moves(n,E,H,P,mode='exact'):
    h,t,L,R,s=H
    if terminal(h,t,L,R):return
    direction=direct(h,t,0,n) if mode=="unclipped" else direct(h,t,L,R)
    for i,(x,y,c) in enumerate(E):
        if incident(P,x) or incident(P,y):continue
        for a,b in ((x,y),(y,x)):
            if (a-h)*direction<=0 or (h-a)%2==0:continue
            p,q=sorted((h,a))
            if p<=b<=q:continue
            I=bits(p,q)
            U=bits(p+1,q-1)
            inside=frozenset(e for e in P if p<=e<q)
            if mode!='no_inner' and not inside<=U:continue
            Q=P-inside|I
            l,r=bounds(n,Q)
            j=t-c+sum(1-e%2 for e in I)-sum(1-e%2 for e in U)
            k=s+len(I)-len(inside)
            if l>r:
                assert mode!='exact'
                continue
            if 0<=j<=n and k<=n:
                assert k>s and not incident(Q,b)
                yield (b,j,l,r,k),Q,(i,a,b,p,q)

def exact(n,E,h,t,mode='exact'):
    @lru_cache(None)
    def go(H,P):
        u,v,L,R,s=H
        assert len(P)==s and not incident(P,u) and bounds(n,P)==(L,R)
        if terminal(u,v,L,R):return ((),)
        A=[]
        for J,Q,move in moves(n,E,H,P,mode):
            for T in go(J,Q):A.append((move,)+T)
        return tuple(A)
    return go((h,t,0,n,0),frozenset())

def witness(n,E,h,t,T):
    H=(h,t,0,n,0)
    P=frozenset()
    route=[(H,P)]
    for z in T:
        (H,P),=[(J,Q) for J,Q,m in moves(n,E,H,P) if m==z]
        route.append((H,P))
    assert terminal(*H[:4])
    Y=bits(0,2*H[1])|bits(2*H[1]+1,2*n)
    F=set()
    for a in range(len(T)-1,-1,-1):
        i,u,b,p,q=T[a]
        assert bits(p,q)<=Y and i not in F
        Y=Y-bits(p,q)|bits(p+1,q-1)
        F.add(i)
        (v,r,L,R,s),P=route[a]
        assert P<=Y
        V=[v]+[j for e in Y for j in (e,e+1)]+[j for x in F for j in E[x][:2]]
        assert sorted(V)==list(range(2*n+1))
        assert r==sum(1-e%2 for e in Y)+sum(E[x][2] for x in F)
        assert min((j for x in F for j in E[x][:2] if (j-v)*(u-v)>0),key=lambda j:abs(j-v))==u
    return frozenset(F)

def audit(n,E,stat):
    known=oracle(n,E)
    for h,t in product(range(2*n+1),range(n+1)):
        T=exact(n,E,h,t)
        known_sets=known[h,t]
        A=[witness(n,E,h,t,x) for x in T]
        assert len(A)==len(set(A)) and set(A)<=set(known_sets)
        assert bool(A)==bool(known_sets)
        stat['targets']+=1
        if T:
            m=min(map(len,known_sets))
            assert min(map(len,A))==m
            assert Counter(X for X in A if len(X)==m)==Counter(X for X in known_sets if len(X)==m)
            stat['yes']+=1
            stat['processes']+=len(T)
            stat['optimal']+=sum(len(x)==m for x in T)
            stat['nonrepresented']+=len(known_sets)-len(A)

def segment_family(k,s):
    n=2*s+4*k
    H=2*s
    E=[(H+4*i+1,H+4*i+4,1) for i in range(k)]
    T=exact(n,E,H,s+2*k)
    assert len(T)==1 and len(T[0])==k
    assert oracle(n,E)[H,s+2*k]==[frozenset(range(k))]
    assert witness(n,E,H,s+2*k,T[0])==frozenset(range(k))
    return T[0]

if __name__=='__main__':
    stat=Counter()
    for n in range(3):
        candidates=[(i,j) for i,j in combinations(range(2*n+1),2) if j>i+1]
        for choices in product((-1,0,1),repeat=len(candidates)):
            E=[(i,j,c) for (i,j),c in zip(candidates,choices) if c>=0]
            audit(n,E,stat)
            stat['graphs']+=1
    print('exhaustive simple n=0,1,2',dict(stat),flush=True)
    rng=Random(3101)
    stat=Counter()
    for _ in range(1000):
        n=rng.randrange(1,6)
        E=[tuple(sorted(rng.sample(range(2*n+1),2)))+(rng.randrange(2),) for _ in range(rng.randrange(1,10))]
        audit(n,E,stat)
        stat['graphs']+=1
    print('random multigraphs',dict(stat),flush=True)
    for k in range(1,13):
        T=segment_family(k,1)
    print('forced segments k=12',T,flush=True)

def diamonds(k,pad=True):
    X=6*k+1
    t=X+4
    n=2*t if pad else t
    arcs=[(X,X+2),(X+2,t)]
    for a in range(1,X,6):
        for b in (a+2,a+4):arcs.extend([(a,b),(b,a+6)])
    E=[(2*u+1,2*v,1) for u,v in arcs]
    family=[((2,t,0,n,0),frozenset())]
    for step in range(2*k+1):
        family=[(J,Q) for H,P in family for J,Q,z in moves(n,E,H,P) if z[4]-z[3]==1]
    key=(2*(X+2),t,X+1,n,2*k+1)
    assert {H for H,P in family}=={key}
    assert len(family)==len({P for H,P in family})==2**k
    for H,P in family:
        assert len(P)==2*k+1 and all(i+2 not in P for i in P)
        assert any(terminal(*J[:4]) for J,Q,z in moves(n,E,H,P))
    if not pad or k<=2:
        T=exact(n,E,2,t)
        assert len(T)==2**k and all(len(q)==2*k+2 for q in T)
    return key,len(family)

if __name__=='__main__':
    for k in range(1,9):
        a=diamonds(k,False)
        b=diamonds(k,True)
    print('diamonds k=8',a,b)
