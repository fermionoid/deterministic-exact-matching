"""Independent enumeration and certificate checks. No imports from pinned_cuts.
Vertices 2i=U_i and 2i+1=V_i. Undirected physical edges are sorted pairs.
"""
from itertools import combinations
from collections import Counter
from functools import lru_cache

def edge(a,b):
    assert a!=b
    return (a,b) if a<b else (b,a)

def U(i):return 2*i
def V(i):return 2*i+1

def base(n):
    X={edge(V(i),U((i+1)%n)) for i in range(n)}
    Y=[edge(U(i),V(i)) for i in range(n)]
    return X,Y

def family(n):
    assert n>=3 and n%2
    X,Y=base(n)
    W=2*n*n+1
    C={e:4*n for e in Y}
    charged={edge(V(n-1),U(0))}
    for i,j in combinations(range(n),2):
        C[edge(V(i),U(j))]=int(i+1!=j)
        charged.add(edge(U(i),U(j)))
        C[edge(U(i),U(j))]=W+1
        C[edge(V(i),V(j))]=1
    C[edge(V(n-1),U(0))]=W
    return X,Y,C,charged

def witness(n,T):
    J=[i for i in range(n) if i not in T]
    assert len(J)>=2
    return ({edge(U(i),V(i)) for i in T}
          | {edge(U(J[0]),U(J[1])),edge(V(J[-2]),V(J[-1]))}
          | {edge(V(i),U(j)) for i,j in zip(J,J[2:])})

def matching(n,M):
    return len(M)==n and {a for e in M for a in e}==set(range(2*n))

def one_cycle(n,X,M,spanning=False):
    # An alternating traversal must exhaust the whole symmetric difference.
    if not matching(n,X) or not matching(n,M):return False
    P=X^M
    if not P or (spanning and len(P)!=2*n):return False
    adj={x:y for a,b in X for x,y in ((a,b),(b,a))}
    other={x:y for a,b in M for x,y in ((a,b),(b,a))}
    s=min(min(e) for e in P)
    v=s;seen=set()
    while v not in seen:
        seen.update((v,adj[v]))
        v=other[adj[v]]
    return v==s and len(seen)==len(P)

def cuts(n,X,Z,T):
    # Direct 2^n test on all X-contracted cuts (small instances only).
    block={v:i for i,e in enumerate(sorted(X)) for v in e}
    A={block[x] for e in T for x in e}
    for s in range(1,1<<(n-1)):
        side=lambda x: (s>>x)&1
        if len({side(x) for x in A})>1:
            assert sum(side(block[x])!=side(block[y]) for x,y in Z)>=2

def optima(n,C,F):
    # DP branching on a maximum-degree remaining vertex.
    inc=[{} for _ in range(2*n)]
    for e,w in C.items():
        x,y=e
        inc[x][y]=inc[y][x]=(w,int(e in F))
    @lru_cache(None)
    def rec(S):
        if not S:return ((0,1),(10**20,0))
        v=max(S,key=lambda i:sum(x in S for x in inc[i]))
        best=[(10**20,0)]*2
        for u in S&inc[v].keys():
            w,q=inc[v][u]
            for b,(a,m) in enumerate(rec(S-{v,u})):
                if not m:continue
                r=q^b
                if w+a<best[r][0]:best[r]=(w+a,m)
                elif w+a==best[r][0]:best[r]=(w+a,m+best[r][1])
        return tuple(best)
    return rec(frozenset(range(2*n)))

def price(C,M):return sum(C[e] for e in M)

def test(k):
    n=2*k+1;W=2*n*n+1
    X,Y,C,F=family(n)
    assert len(C)==3*n*(n-1)//2+n+1
    assert one_cycle(n,X,set(Y),True)
    assert price(C,X)==W and len(X&F)==1
    assert price(C,Y)==4*n*n and not (set(Y)&F)
    if n<=11:assert optima(n,C,F)==((4*n*n,1),(W,1))
    count=0;maxcost=0
    for h in range(k+1):
        for T in combinations(range(n),h):
            Z=witness(n,T)
            assert Z<=C.keys() and Z&set(Y)=={Y[i] for i in T}
            assert len(Z&F)==1 and one_cycle(n,X,Z,True)
            assert price(C,Z)==W+4*n*h+n-h<4*n*n
            if n<=9:cuts(n,X,Z,[Y[i] for i in T])
            maxcost=max(maxcost,price(C,Z));count+=1
    print('k, vertices, edges, pins incl. empty, X, maxZ, Y',k,2*n,len(C),count,W,maxcost,4*n*n)

def twelve():
    X={edge(2*i,2*i+1) for i in range(6)}
    Y=[edge(2*i+1,(2*i+2)%12) for i in range(6)]
    extra=[(0,4,9,1),(2,6,4,1),(2,10,1,1),(4,8,0,1),(0,5,0,0),
           (1,8,0,1),(3,5,6,0),(7,9,6,1),(1,3,6,0),(3,9,0,1),(1,11,0,1)]
    C={e:0 for e in X}
    C.update(dict(zip(Y,[4,6,1,0,4,0])))
    C.update({(a,b):c for a,b,c,q in extra})
    F={Y[5]}|{(a,b) for a,b,c,q in extra if q}
    assert optima(6,C,F)==((0,1),(15,1))
    assert one_cycle(6,X,set(Y),True)
    # Enumerate all 23 choose 6 subsets, independent of vertex pairing recursion.
    hist=Counter(); masks=set(); cheap=[]
    for sub in combinations(C,6):
        Z=set(sub)
        if not matching(6,Z):continue
        w=price(C,Z)
        hist[len(F&Z)%2,w]+=1
        if w<15:cheap.append(Z)
        if w<15 and one_cycle(6,X,Z):
            masks.add(frozenset(i for i in range(6) if Y[i] in Z))
    assert sum(hist.values())==28
    assert sorted(hist.items())==[((0,0),1),((0,1),2),((0,4),4),((0,7),3),((0,10),1),
        ((0,11),1),((0,14),7),((0,25),1),((1,15),1),((1,16),5),((1,19),1),((1,23),1)]
    rows=[([0,1],[(0,5)]),([0,2,3],[(0,4),(3,9)]),([0,4,5],[(3,5),(4,8)]),
          ([1,2,5],[(1,8),(2,10),(7,9)]),([1,3,4],[(0,5),(1,11),(2,6)]),
          ([2,3,4],[(0,4),(1,11)]),([3,4,5],[(1,3),(2,6)])]
    for i,(I,other) in enumerate(rows):
        T={Y[j] for j in I}
        Z=T|set(other)
        used={u for e in Z for u in e}
        Z|={e for e in X if used.isdisjoint(e)}
        assert one_cycle(6,X,Z) and price(C,Z)==(10 if not i else 14)
        assert not len(Z&F)%2
        cuts(6,X,Z,T)
    assert {frozenset(I) for I,_ in rows}=={s for s in masks if not any(s<t for t in masks)}
    assert all(any(set(t)<=s for s in masks) for t in combinations(range(6),2))
    missing=[t for t in combinations(range(6),3) if all(not set(t)<=s for s in masks)]
    assert all(not any({Y[i] for i in t}<=Z for Z in cheap) for t in missing)
    print('twelve: PM, maximal cheap masks, missing triples (single circle)',sum(hist.values()),len(rows),len(missing))

def bip_gap():
    X=set(base(4)[1])
    C={e:0 for e in X}
    arcs=[(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
    a,b,c,d,p,q=[edge(U(i),V(j)) for i,j in arcs]
    C.update({e:1 for e in (a,b,c,d,p,q)})
    F={d,p,q}
    PM={frozenset(M) for M in combinations(C,4) if matching(4,M)}
    assert len(PM)==4 and optima(4,C,F)==((0,1),(4,1))
    Z=next(M for M in PM if a in M and d in M and q in M)
    assert price(C,Z)==3 and one_cycle(4,X,Z)
    assert min(price(C,M) for M in PM if a in M and c in M)==4
    print('bipartite: pins a,d admit cost 3; a,c minimum 4')

if __name__=='__main__':
    bip_gap()
    twelve()
    for k in (1,2,3,4,5,6,7):test(k)

