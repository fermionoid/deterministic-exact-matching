"""Direct signed-word multiplication and truncated, right-normalized row solving."""
from ultra_check_30_graph import solver,relations,audit_sets,overlap
from collections import Counter
from itertools import combinations,permutations,product
from fractions import Fraction
from functools import lru_cache
from random import Random


def add(D,k,v):
    if v:
        D[k]=D.get(k,0)+v
        if not D[k]:del D[k]


def canonical(exchange):
    def pair(i,j):return (min(i,j),max(i,j))
    @lru_cache(None)
    def sort(w):
        if not w:return ()
        x,i=min((x,i) for i,x in enumerate(w) if all(pair(x,y) in exchange for y in w[:i]))
        return (x,)+sort(w[:i]+w[i+1:])
    return sort


def build(v,E,F,color,weights=None):
    V=frozenset(range(v));n=v//2
    perfect,near,active=solver(E)
    assert active(V)==V
    P=near(V)
    K=audit_sets(V,E,P,near,active)
    first,second=relations(V,E,F,P,K,perfect)
    canon=canonical(first|second)
    vals=weights if weights is not None else {i:1 for i in F}
    poly=[{} for _ in range((n+1)*v)]
    allorders=0
    for h,M in P:
        seq=(h,)+sum((E[i] for i in sorted(M)),())
        d=(-1)**sum(x>y for x,y in combinations(seq,2))
        for i in M&F:d*=vals[i]
        words=set()
        for w in permutations(sorted(M-F)):
            if all(not K[x]<K[y] for x,y in combinations(w,2)):
                words.add(canon(w));allorders+=1
        assert len(words)==1
        p=poly[len(M&color)*v+h]
        w=words.pop()
        assert w not in p
        if d:p[w]=d
    L=[[] for _ in range((n+2)*v)]
    for e,(i,j) in enumerate(E):
        assert i<j
        w=() if e in F else (e,)
        for t in range(n+1):
            z=(t+int(e in color))*v
            L[z+i].append((t*v+j,vals.get(e,1),w))
            L[z+j].append((t*v+i,-vals.get(e,1),w))
    def apply(L,p):
        out=[]
        for row in L:
            A={}
            for j,c,w in row:
                for y,d in p[j].items():add(A,canon(w+y),c*d)
            out.append(A)
        return out
    assert not any(apply(L,poly))
    return poly,L,canon,apply,allorders


def Cinv(C):
    k=len(C)
    A=[{**x,i+k:1} for i,x in enumerate(C)]
    for i in range(k):
        j=next(j for j in range(i,k) if i in A[j])
        A[i],A[j]=A[j],A[i]
        p=Fraction(A[i][i])
        A[i]={h:v/p for h,v in A[i].items()}
        for j in range(k):
            if j==i or i not in A[j]:continue
            t=A[j][i]
            for l,x in A[i].items():add(A[j],l,-x*t)
    return [{h-k:v for h,v in R.items() if h>=k} for R in A]


def evaluate(E,color,v,steps,reverse=False):
    n=v//2
    F=set(range(v-1))
    poly,L,canon,apply,_=build(v,E,F,color)
    m=len(poly)
    b={};C=[];D=[]
    rows=L[::-1] if reverse else L
    for row in rows:
        a={}
        for j,c,w in row:
            if not w:add(a,j,Fraction(c))
        original=a.copy()
        while a:
            i=min(a);t=a[i]
            if i not in b:
                b[i]={j:c/t for j,c in a.items()}
                C.append(original)
                D.append([(j,c,w) for j,c,w in row if w])
                break
            for j,c in b[i].items():add(a,j,-c*t)
    assert len(C)==m-1
    tested=0
    for rho,Y in enumerate(poly):
        if () not in Y:continue
        R=Cinv(C+[{rho:1}])
        inv=[[(j,c,()) for j,c in row.items()] for row in R]
        g0=[{} for _ in range(m)];g0[-1]={():1}
        Q=apply(inv,g0)
        for r in range(steps+1):
            # Check (series at r) * P_rho in degree r by convolution below.
            if r==0:S=[{} for _ in range(m)]
            for i,A in enumerate(Q):
                for w,c in A.items():
                    assert len(w)==r
                    add(S[i],w,c)
            if r<steps:
                Q=apply(inv,apply(D+[[]],Q))
                Q=[{w:-c for w,c in A.items()} for A in Q]
        for i,A in enumerate(S):
            prod={}
            for w,c in A.items():
                for u,d in Y.items():
                    if len(w)+len(u)<=steps:add(prod,canon(w+u),c*d)
            assert prod==poly[i]
        assert S[rho]=={():1}
        for i,A in enumerate(poly):
            assert bool(A)==any(len(w)<=n for w in S[i])
        tested+=1
    assert tested==n+1
    return tested


def boundary():
    V,E,F=overlap()
    build(7,E,F,{0,1,2},{j:Fraction((-1)**j*(j+1),j+2) for j in F})
    E=[(0,1),(1,2),(2,3),(3,4),(0,2),(1,3)]
    color={0,2,4,5}
    P,L,canon,apply,_=build(5,E,set(range(4)),color)
    print('nonzero P',[(i,p) for i,p in enumerate(P) if p])
    other=P[:];other[14]={():1,(4,5):-1}
    assert apply(L,other)[13]=={(5,4):1,(4,5):-1}
    left=[{} for _ in P]
    for i,p in enumerate(P):
        for j in range(3):
            for w,c in p.items():
                u=(5,4)*j+w
                if len(u)<=4:add(left[i],u,c)
    fail={w:c for w,c in apply(L,left)[13].items() if len(w)<=4}
    assert fail=={(5,5,4,4):1,(5,4,5,4):-1}
    print('left multiplication failure',fail)
    evaluate(E,color,5,6)
    E=[(0,1),(1,2),(0,1),(0,1)]
    evaluate(E,{0,2},3,5)
    # Letters on overlapping adjacent edges, where the second condition matters.
    E=[(0,1),(1,2)]
    P,L,canon,apply,_=build(3,E,set(),{0})
    assert canon((0,1))==canon((1,0))


if __name__=='__main__':
    boundary()
    v=5;tree=[(i,i+1) for i in range(v-1)];F=set(range(v-1))
    other=[e for e in combinations(range(v),2) if e not in tree]
    stats=Counter()
    for z in product(range(3),repeat=len(other)):
        E=tree+[e for e,t in zip(other,z) if t]
        color={0,2}|{i for i,t in enumerate((x for x in z if x),4) if t==2}
        _,_,_,_,cnt=build(v,E,F,color)
        stats['5pt graphs']+=1;stats['orders']+=cnt
        stats['normalized systems']+=evaluate(E,color,v,3,stats['5pt graphs']%2)
    print(dict(stats),flush=True)
    rng=Random(303)
    v=7;tree=[(i,i+1) for i in range(v-1)];F=set(range(v-1))
    other=[e for e in combinations(range(v),2) if e not in tree]
    for trial in range(100):
        E=tree+rng.sample(other,rng.randrange(2,9))
        if trial%3==0:E.append(rng.choice(tree))
        color={0,2,4}|{j for j in range(v-1,len(E)) if rng.randrange(2)}
        _,_,_,_,cnt=build(v,E,F,color)
        stats['7pt graphs']+=1;stats['orders']+=cnt
        stats['normalized systems']+=evaluate(E,color,v,4,trial%2)
    print(dict(stats))


def zero_edge():
    V,E,F=overlap()
    vals={i:int(i!=2) for i in F}
    P,L,canon,apply,_=build(7,E,F,set(),vals)
    assert [i for i,p in enumerate(P) if p]==[5]
    assert all(0 not in w and 1 not in w for w in P[5])
    assert all(c==0 for R in L for j,c,w in R if j==5)
    print('if forest scalar zero, remaining terms',P[5])


if __name__=='__main__':zero_edge()
