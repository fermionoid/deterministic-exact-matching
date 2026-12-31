"""Enumerate physical matchings at a two-vertex separator and at reopened endpoints."""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
stats=Counter()
def graph(edges,weights):
    @lru_cache(None)
    def f(S):
        if not S:
            return ((frozenset(),0),)
        v=min(S)
        return tuple((M|{e},c+weights[e]) for e in edges if v in e[0:2]
                     and e[0] in S and e[1] in S
                     for M,c in f(S-set(e[0:2])))
    def spec(S,Z=frozenset()):
        return {c for M,c in f(frozenset(S)) if M.isdisjoint(Z)}
    return f,spec
def choices(X,k):
    return (frozenset(z) for j in range(k+1) for z in combinations(sorted(X),j))
def bicrit(sizes):
    cut={0,1}
    X=set(range(2,2+sizes[0]))
    Y=set(range(2+sizes[0],2+sum(sizes)))
    V=X|Y|cut
    EX={(a,b,0) for a,b in combinations(sorted(X|cut),2)}
    EX.add((0,1,1))
    EY={(a,b,0) for a,b in combinations(sorted(Y|cut),2) if b!=1}
    E=EX|EY
    Wt={e:sum(((-1)**i)*((1<<(17*i+80))+17*i*i+2*i+1) for i in e[:2]) for e in E}
    _,orig=graph(E,Wt)
    W,=orig(V)
    AX,=orig(X)
    AY,=orig(Y)
    virt=(0,1,2)
    Wt[virt]=W-AX-AY
    _,L=graph(EX|{virt},Wt)
    _,R=graph(EY|{virt},Wt)
    assert L(X|cut)=={W-AY} and R(Y|cut)=={W-AX}
    for D in choices(V,4):
        if len(D)%2:continue
        for Z in choices(E,2):
            p=len(D)+2*len(Z)
            z1,z2=Z&EX,Z&EY
            if D<=X and Z<=EX:
                got={c+AY for c in L((X|cut)-D,Z)}
                stats['freeX']+=1
            elif D<=Y and Z<=EY:
                got={c+AX for c in R((Y|cut)-D,Z)}
                stats['freeY']+=1
            else:
                stats['split']+=1
                got=set()
                for A in choices(cut-D,2):
                    B=cut-D-A
                    d1,d2=(D&X)|(cut-A),(D&Y)|(cut-B)
                    if len(d1)%2 or len(d2)%2:
                        continue
                    w1=z1|({virt} if A==cut else set())
                    w2=z2|({virt} if B==cut else set())
                    assert max(len(d1)+2*len(w1),len(d2)+2*len(w2))<=p
                    got.update(x+y for x in L((X|cut)-d1,w1) for y in R((Y|cut)-d2,w2))
            assert got==orig(V-D,Z)
def petersen():
    V=set(range(10))
    cycle={(i,(i+1)%5,0) for i in range(5)}
    spokes={(i,i+5,0) for i in range(5)}
    E=cycle|spokes|{(i+5,(i+2)%5+5,0) for i in range(5)}
    f,val=graph(E,{e:int(e in cycle) for e in E})
    P=f(frozenset(V))
    assert len(P)==6 and val(V)=={0,2}
    assert all(sum(e in M for M,_ in P)==2 for e in E)
    print('Petersen costs',sorted(c for _,c in P),'half-difference pairing',sum(c for _,c in P)//2)
def reopen():
    V=set(range(8))
    T={(0,1,i) for i in range(5)}
    H={(2,3,0),(4,5,0),(6,7,0),(2,4,0),(3,5,0),(3,6,0),(3,6,1),(5,6,0)}
    extra={(0,4,0),(1,7,0),(0,2,0),(1,2,0)}
    E=T|H|extra
    # H complete PM costs all agree modulo 5. Some initially unusable edges matter after deletion.
    cost={e:5*((-1)**i)*(1<<(167+11*i)) for i,e in enumerate(sorted(E))}
    for e in T:cost[e]+=e[2]
    for e in [(3,6,0),(3,6,1),(5,6,0)]:cost[e]+=sum(e)%5
    lift={e:cost[e]%5 for e in H}
    S={0,1}
    f,w=graph(E,cost)
    _,a=graph(E-H,cost)
    _,b=graph(H,lift)
    assert b(V-S)=={0}
    assert {c%5 for c in w(V)}==set(range(5))
    for J in choices(extra|T,len(extra|T)):
        byD={}
        for D in choices(V-S,len(S)):
            if len(D)%2: continue
            byD[D]={(x+y)%5 for x in a(S|D,J) for y in b(V-S-D)}
        truth={D:set() for D in byD}
        for M,c in f(frozenset(V)):
            if M&J:continue
            D=frozenset(x for e in M if e in extra for x in e[:2] if x not in S)
            truth[D].add(c%5)
        assert byD==truth
        stats['reopen masks']+=1
if __name__=='__main__':
    petersen()
    reopen()
    for pair in ((2,2),(2,4),(4,2)):
        bicrit(pair)
    print(stats)
