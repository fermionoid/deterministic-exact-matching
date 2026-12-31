"""Small exhaustive checks for tight_defect_count and mixed_first_gap.
This is an independent enumerative checker, not the polynomial algorithm.
All test instances have explicit laminar certificates. No nonstandard libraries.
"""
from itertools import combinations
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from random import Random


def matchings(V,E):
    ids={v:[] for v in V}
    for j,(u,v) in E.items():
        ids[u].append((j,v))
        ids[v].append((j,u))
    @lru_cache(None)
    def enum(U):
        if not U:
            return (frozenset(),)
        x=min(U,key=lambda v: len(ids[v]))
        return tuple(T|{i} for i,v in ids[x] if v in U
                     for T in enum(U-{x,v}))
    return enum(frozenset(V))


def rank(F):
    basis={}
    for fs in F:
        # Rank without subtracting an origin. All PM vectors lie in a
        # hyperplane not through zero and their rank is one plus dimension.
        row={v:Fraction(1) for v in fs}
        while row:
            i=min(row)
            if i not in basis:
                pivot=row[i]
                basis[i]={v:x/pivot for v,x in row.items()}
                break
            w=row[i]
            for v,x in basis[i].items():
                z=row.get(v,0)-w*x
                if z:
                    row[v]=z
                else:
                    row.pop(v,None)
    return len(basis)


def parameters(V,E,F):
    H=frozenset().union(*F)
    comp={v:v for v in V}
    for i in H:
        u,v=E[i]
        p,q=comp[u],comp[v]
        if p!=q:
            comp={t:(p if j==q else j) for t,j in comp.items()}
    c=len(set(comp.values()))
    return H,c,len(H)-len(V)+c+1-rank(F)


def crossings(S,E):
    return frozenset(j for j,(u,v) in E.items() if (u in S)!=(v in S))


def parents(A,V):
    return {x:min((y for y in A|{V} if x<y),key=len) for x in A}


def samples(L,h):
    marks={S:(sum(p for T,p in L.items() if S<T),
              sum(p for T,p in L.items() if S<=T)) for S in L}
    offsets=sorted({0,h}|{u%h for I in marks.values() for u in I})
    used=set()
    for a,b in zip(offsets,offsets[1:]):
        alpha=(a+b)/2
        A=frozenset(S for S,(u,v) in marks.items()
                    if (u-alpha)//h < (v-alpha)//h)
        if A not in used:
            yield A
            used.add(A)


def test(n,edges,slack,L,stats):
    V=frozenset(range(n))
    E=dict(enumerate(edges))
    cuts={S:crossings(S,E) for S in L}
    allm=matchings(V,E)
    def excess(M):
        return sum(slack[t] for t in M)+sum(
                p*(len(M&cuts[S])-1) for S,p in L.items())
    prices={M:excess(M) for M in allm}
    vals=sorted(set(prices.values()))
    assert vals and vals[0]==0
    if len(vals)==1:
        return
    g=vals[1]
    F=[M for M in allm if not prices[M]]
    H,c,b=parameters(V,E,F)
    assert b>=0
    scale=8+8*c+(1+4*c)*b*(1<<b)
    h=Fraction(g,4*scale)
    tau=Fraction(g,8*c)
    stats["instances"]+=1
    stats["positive_b"]+=int(b>0)
    stats["disconnected"]+=int(c>1)
    stats["assignments"]+=len(allm)
    best={M:10**20 for M in allm}
    for A in samples(L,h):
        tree=parents(A,V)
        nodes=A|{V}
        stats["trees"]+=1
        for M in allm:
            use=sum(len(M&cuts[S])-1 for S in A)
            best[M]=min(best[M],use)
        for X in nodes:
            stats["blocks"]+=1
            kids={Y for Y in A if tree[Y]==X}
            side=kids|({V-X} if X!=V else set())
            bags=list(side)+[frozenset([i]) for i in X if all(i not in y for y in kids)]
            bag={a:j for j,Y in enumerate(bags) for a in Y}
            P=set(range(len(bags)))
            Es={i:(bag[u],bag[v]) for i,(u,v) in E.items() if bag[u]!=bag[v]}
            local={S for S in L if S not in A and S<=X and not any(S<=Y for Y in kids)}
            stats["unmarked"]+=len(local)
            assert all(sum(L[S] for S in local if i in S)<=h for i in X)
            assert all(not (cuts[S]-Es.keys()) for S in local)
            Fp=frozenset(
                   frozenset(j for j in M if j in Es) for M in F)
            Hl,cl,bl=parameters(P,Es,Fp)
            assert cl<=c and 0<=bl<=b
            def phi(T):
                return sum(L[S]*(len(T&cuts[S])-1) for S in local)
            def addon(Y,e,M):
                inside=frozenset(i for i in M if set(E[i])<=Y)
                ends=frozenset(E[e])&Y
                if Y in kids:
                    local_sets=[S for S in L if S<=Y]
                else:
                    local_sets=[S if S.isdisjoint(X) else V-S for S in L if not S<=X]
                    local_sets=list(zip(local_sets,[p for S,p in L.items() if not S<=X]))
                if Y in kids:
                    # Independently check (5) for zero vertex prices.
                    up=sum(slack[i]+sum(l for S,l in L.items() if i in cuts[S]) for i in inside)
                    t=up+sum(L[S]*(len(ends&S)-1) for S in local_sets)
                    a=sum(slack[i] for i in inside)+sum(
                         L[S]*(len((inside|{e})&cuts[S])-1) for S in local_sets)
                    assert t==a
                    stats["prices"]+=1
                    return a
                return sum(slack[i] for i in inside)+sum(
                      l*(len((inside|{e})&crossings(S,E))-1) for S,l in local_sets)
            opt={i:None for i in Es}
            tables={i:{Y:set() for Y in side if i in crossings(Y,E)} for i in Es}
            for Y in side:
                cut=crossings(Y,E)
                for M in allm:
                    of=M&cut
                    if len(of)!=1:
                        continue
                    i=next(iter(of))
                    if i not in Es:
                        continue
                    w=addon(Y,i,M)
                    assert w>=0
                    tables[i][Y].add(w)
            for i,choices in tables.items():
                if all(choices.values()):
                    opt[i]=slack[i]+sum(min(A) for A in choices.values())
            assert all(opt[i]==0 for i in Hl)
            for M in allm:
                T=M.intersection(Es)
                if all(len(M&crossings(Y,E))==1 for Y in side):
                    assert prices[M]==phi(T)+sum(slack[i]+sum(
                          addon(Y,i,M) for Y in tables[i]) for i in T)
                    stats["local_lifts"]+=1
            for T in matchings(P,Es):
                assert phi(T)>=0
                stats["local_matchings"]+=1
                if T<=Hl:
                    assert phi(T)==0
                if all(opt[i] is not None and opt[i]<tau for i in T):
                    assert T<=Hl
                    stats["cheap_matchings"]+=1
                if T-Hl and all(opt[i] is not None for i in T):
                    assert phi(T)+sum(opt[i] for i in T)>=g
                    stats["activated"]+=1
            stats["cheap_but_unavailable"]+=sum(
                 opt[i] is not None and opt[i]<tau and i not in Hl for i in Es)
    assert all(best[M] <= prices[M]/h for M in allm)


def random_instance(n,generator):
    r=generator
    E=[(2*i,2*i+1) for i in range(n//2)]
    extra=[i for i in combinations(range(n),2) if i not in E and r.random()<.44]
    l=[0]*len(E)+[r.choice((0,0,1,5,2000,5000)) for e in extra]
    L={}
    for _ in range(15):
        i=r.randrange(n//2)
        R=r.sample([j for j in range(n//2) if i!=j],r.randrange(1,n//2-1))
        S=frozenset([2*i+r.randrange(2)]+[a for j in R for a in (2*j,2*j+1)])
        if all(S<=T or T<=S or not (S&T) for T in L):
            L[S]=r.choice((1,2,10,800))
    return n,E+extra,l,L


def odd_bags(n,r):
    E=list(combinations(range(n),2))
    # Planted disjoint triples touch one boundary port in every optimum.
    # Center and triples are dense, permitting arbitrary brick count.
    L={frozenset(range(3*j,3*j+3)):r.choice([9,17,109])
       for j in range(n//3)}
    l=[0 if r.random()<.82 else r.choice([1,15,21,327])
       for _ in E]
    for j,(u,v) in enumerate(E):
        if (v==u+1 and u%3==0) or (u%3==v%3==2) or u>=3*(n//3)-1:
            l[j]=0
    return n,E,l,L


def cycle(n,generator):
    r=generator
    E=[(i,(i+1)%n) for i in range(n)]
    extra=[(i,j) for i,j in combinations(range(n),2) if
           (i-j)%n not in (1,n-1) and r.random()<.33]
    low=(r.randrange(2))
    l=[0]*n+[r.choice([0,1,3]) if i%2==low and j%2==low else r.choice(
        [9000,5000,3400]) for i,j in extra]
    L={}
    for _ in range(15):
        a=r.randrange(n)
        S=frozenset((a+i)%n for i in range(3+2*r.randrange(n//2-2)))
        if all(S<=T or T<=S or not (S&T) for T in L):
            L[S]=r.choice((1,1,2,4,100,280))
    return n,E+extra,l,L


if __name__=="__main__":
    counters=Counter()
    rng=Random(390)
    for gen in (random_instance,cycle):
        for n in (6,8,10,12):
            for _ in range(65):
                test(*gen(n,rng),counters)
    for n in (6,8,10):
        for _ in range(10):
            test(*odd_bags(n,rng),counters)
    print(counters)
