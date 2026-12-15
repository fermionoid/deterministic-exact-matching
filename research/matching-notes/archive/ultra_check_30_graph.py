"""Enumerate small graph/forest pairs and attack width and letter constraints."""
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from random import Random


def vertices(E,M):
    return frozenset(x for i in M for x in E[i])


def forest(E,edges):
    comp={}
    for i in edges:
        a,b=E[i]
        A=comp.get(a,{a});B=comp.get(b,{b})
        if A==B:return False
        R=A|B
        for j in R:comp[j]=R
    return True


def solver(E):
    @lru_cache(None)
    def perfect(S):
        if not S:return (frozenset(),)
        if len(S)%2:return ()
        u=min(S)
        return tuple(M|{j} for j,(x,y) in enumerate(E)
                     if u in (x,y) and x in S and y in S for M in perfect(S-{x,y}))
    def near(S):return [(v,M) for v in sorted(S) for M in perfect(S-{v})]
    def active(S):
        D={v for v in S if perfect(S-{v})}
        return D|{j for a,b in E if a in S and b in S and (a in D or b in D) for j in (a,b)}
    return perfect,near,active


def sign(E,h,M):
    return (-1)**(h+sum(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations([E[i] for i in M],2)))


def width(R,K):
    return max(j for j in range(len(R)+1) for S in combinations(R,j)
               if all(not K[e]<=K[f] and not K[f]<=K[e] for e,f in combinations(S,2)))


def relations(V,E,F,P,K,perfect):
    letters=set(K)-F
    first=set();second=set()
    for i,j in combinations(sorted(letters),2):
        pair=(i,j)
        endpoints=vertices(E,pair)
        if len(endpoints)==3 and perfect(V-endpoints):second.add(pair)
        if not K[i]<=K[j] and not K[j]<=K[i] and any(i in M and j in M for _,M in P):
            first.add(pair)
    return first,second


def audit_sets(V,E,P,near,active):
    used=set().union(*(M for _,M in P))
    K={e:V-active(V-set(E[e])) for e in used}
    Ep=[E[i] for i in used]
    _,_,after=solver(Ep)
    assert after(V)==V
    for e in used:
        assert K[e]==V-after(V-set(E[e]))
    for h,M in P:
        for e in M:
            assert h not in K[e] and all(not (set(E[f])&K[e]) or set(E[f])<=K[e] for f in M)
        for e,f in permutations(M,2):
            assert (set(E[f])<=K[e])==(K[f]<K[e])
            assert K[e]!=K[f]
            assert (not K[f]<K[e])==any(u in E[f] and e in N for u,N in P)
    return K


def audit_dp(V,E,F,P,K,color,perfect,stats):
    letters=set(K)-F
    def red(M):return len(M&color)
    actual={(h,red(M)) for h,M in P}
    W=[width(M-F,K) for h,M in P]
    members={frozenset()}
    for k in range(max(W)+1):
        if k:members.update(frozenset().union(*(K[i] for i in J)) for J in combinations(letters,k))
        # Independent comparison of the width-cutoff pretest for each hole.
        bad=set()
        for J in combinations(letters,k+1):
            T=vertices(E,J)
            if len(T)!=2*len(J) or width(J,K)<=k:continue
            for h in V-T:
                if perfect(V-T-{h}):bad.add(h)
        assert bad=={h for (h,M),w in zip(P,W) if w>k}
        table={S:{} for S in members}
        table[frozenset()][0]=frozenset()
        output=set()
        def base(S):
            sol=[m for m in perfect(S) if m<=F]
            assert len(sol)<=1
            return sol
        for S in sorted(members,key=len):
            for e in letters:
                D=S|K[e]
                if D not in members or set(E[e])&S:continue
                for extra in base(D-S-set(E[e])):
                    for a,M in table[S].items():
                        X=M|extra|{e}
                        assert X in perfect(D) and red(X)==a+red(extra|{e})
                        table[D][red(X)]=X
            for h in V-S:
                for X in base(V-S-{h}):
                    for a,M in table[S].items():
                        assert M|X in perfect(V-{h})
                        output.add((h,a+red(X)))
        needed={(h,red(M)) for (h,M),w in zip(P,W) if w<=k}
        assert needed<=output<=actual
        stats['table passes']+=1
        stats['extra pairs']+=len(output-needed)


def audit_drop(E,F,P,first,stats):
    # Give every other pair permission to commute. All colors zero, forest values one.
    # Enumerate all possible projected orders rather than using a K-order.
    for e,f in first:
        T={e,f}
        terms=[i for i,(h,M) in enumerate(P) if T<=M]
        if len(terms)>8:continue
        rem={}
        for i,(h,M) in enumerate(P):
            common=M-F
            for j,(x,y) in enumerate(E):
                if h not in (x,y):continue
                row=x+y-h
                visible=common|({j} if j not in F else set())
                key=(row,tuple(sorted(visible)))
                rem.setdefault(key,[]).append((i,j,(-1 if h<row else 1)*sign(E,h,M)))
        assert all(len(L)==2 and sum(s for i,j,s in L)==0 for L in rem.values())
        relevant=[L for (row,S),L in rem.items() if T<=set(S)]
        for choice in product(((e,f),(f,e)),repeat=len(terms)):
            orders=dict(zip(terms,choice))
            possible=True
            for L in relevant:
                y=Counter()
                for i,j,s in L:
                    seq=((j,) if j in T else ())+orders.get(i,tuple(sorted(P[i][1]&T)))
                    y[seq]+=s
                if any(y.values()):
                    possible=False;break
            assert not possible,(E,F,e,f,orders)
            stats['order assignments']+=1
        stats['dropped first pairs']+=1


def audit(V,E,F,color,stats):
    assert forest(E,F)
    perfect,near,active=solver(E)
    P=near(V)
    if not P or active(V)!=V:return
    K=audit_sets(V,E,P,near,active)
    first,second=relations(V,E,F,P,K,perfect)
    stats['instances']+=1
    stats['intersecting incomparable']+=sum(bool(K[i]&K[j]) for i,j in first)
    stats['properly nested']+=sum(K[i]<K[j] for i,j in permutations(set(K)-F,2)
                                   if any({i,j}<=M for h,M in P))
    audit_drop(E,F,P,first,stats)
    audit_dp(V,E,F,P,K,color,perfect,stats)


def overlap():
    V=frozenset(range(7))
    E=[(0,1),(2,3),(4,5),(0,6),(2,6),(1,3),(0,4),(2,4)]
    F={2,3,4,5,7}
    perfect,near,active=solver(E);P=near(V)
    K=audit_sets(V,E,P,near,active)
    print('overlap K',[(j,sorted(K[j])) for j in sorted(K)])
    print('overlap PM',[(h,sorted(M)) for h,M in P])
    print('relations',relations(V,E,F,P,K,perfect))
    stat=Counter();audit(V,E,F,{0,1,2},stat);print('overlap tests',stat)
    return V,E,F


if __name__=='__main__':
    overlap()
    stats=Counter()
    for n in (3,5):
        V=frozenset(range(n));edges=list(combinations(range(n),2))
        for z in product(range(3),repeat=len(edges)):
            E=[e for e,t in zip(edges,z) if t]
            F={i for i,t in enumerate(x for x in z if x) if t==1}
            if forest(E,F):audit(V,E,F,{j for j in range(len(E)) if j%3},stats)
    print('exhaustive',dict(stats),flush=True)
    rng=Random(30001)
    stats=Counter()
    for _ in range(700):
        V=frozenset(range(7));edges=list(combinations(range(7),2));rng.shuffle(edges)
        E=edges[:rng.randint(6,13)]
        if rng.randrange(2):E+=[rng.choice(E)]
        F=set()
        for j in range(len(E)):
            if rng.randrange(2) and forest(E,F|{j}):F.add(j)
        audit(V,E,F,{i for i in range(len(E)) if rng.randrange(2)},stats)
    print('seven vertices',dict(stats))


def nearby():
    V=frozenset(range(5))
    E=[(0,1),(0,2),(0,3),(1,2),(1,4),(3,4)]
    perfect,near,active=solver(E)
    K=audit_sets(V,E,near(V),near,active)
    target=frozenset((2,4))
    assert K[0]==V-{2}==K[2]|K[4] and width(target,K)==2
    assert [M for h,M in near(V) if h==2 and {2,4}<=M]==[target]
    stat=Counter();audit(V,E,set(),{2,4},stat)
    assert stat['extra pairs']>0
    print('width frontier has extras',dict(stat))
    V=frozenset(range(7))
    E=[(0,1),(1,2),(1,3),(3,4),(4,5),(5,6)]
    perfect,near,active=solver(E)
    assert active(V)=={0,1,2}
    assert V-active(V-{3,4})==V-active(V-{5,6})=={3,4,5,6}
    assert not perfect(frozenset((3,4)))[0]<={0,1,2,4}
    assert not perfect(frozenset((5,6)))[0]<={0,1,2,4}
    print('inactive pair example',near(V))


if __name__=='__main__':nearby()
