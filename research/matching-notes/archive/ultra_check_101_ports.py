"""No flow black box. Enumerate every vertex cut in each tested block,
then compute all terminal-set linkages before and after the torso.
Also test the flat recursion by brute force on small binary matroids.
"""
from itertools import combinations, product
from random import Random
from collections import Counter
R=Random(10102)

def subsets(U,k=None):
    for i in range((len(U) if k is None else k)+1):
        for s in combinations(U,i):yield frozenset(s)

def reachable(E,A,Z=frozenset()):
    seen=set(A)-Z
    todo=list(seen)
    for u in todo:
        for v in E[u]-Z-seen:
            seen.add(v);todo.append(v)
    return seen

def routes(E,a,b,used=frozenset()):
    if a in used:return
    if a==b:
        yield used|{a};return
    for w in E[a]-used-{a}:yield from routes(E,w,b,used|{a})

def sets_of_paths(E,I,O):
    # Enumerate one path per chosen input, keeping the actual output identities.
    got=set()
    choices={(x,y):list(routes(E,x,y)) for x in I for y in O}
    def rec(j,seen,pairs):
        if j==len(I):
            got.add(pairs);return
        x=I[j]
        rec(j+1,seen,pairs)
        for y in O:
            for path in choices[x,y]:
                if not seen&path:rec(j+1,seen|path,pairs|{(x,y)})
    rec(0,frozenset(),frozenset())
    return got

def mask(pairings):
    return {(frozenset(x for x,y in P),frozenset(y for x,y in P)) for P in pairings}

def block(n,A,ins,outs):
    I=list(range(n,n+len(ins)))
    O=list(range(n+len(ins),n+len(ins)+len(outs)))
    E={x:set() for x in I+O+list(range(n))}
    for u,v in list(A)+list(zip(I,ins))+list(zip(outs,O)):E[u].add(v)
    cuts=list(subsets(list(E),min(len(I),len(O))))
    Z=set(I+O)
    for P,Q in product(subsets(I),subsets(O)):
        cut=next(c for c in cuts if not reachable(E,P,c)&Q)
        Z.update(cut)
    B={u:set() for u in Z}
    for u in Z:
        unseen=[u]
        processed={u}
        for x in unseen:
            for y in E[x]-processed:
                processed.add(y)
                if y in Z:B[u].add(y)
                else:unseen.append(y)
    direct=sets_of_paths(E,I,O)
    proxy=sets_of_paths(B,I,O)
    assert direct<=proxy and mask(direct)==mask(proxy),(E,Z,B,direct,proxy)
    return len(E)-len(B),proxy-direct

def test_ports():
    # Complete reachability does not imply the prescribed pairing can be restored.
    # 0,1 inputs, 2,3 outputs, 4 shared, two extra bypasses.
    A=[(0,4),(1,4),(4,2),(4,3),(0,3),(1,2)]
    removed,lost=block(5,A,[0,1],[2,3])
    assert frozenset({(5,7),(6,8)}) in lost and removed==5
    assert block(5,A+[(2,0),(3,1)],[0,1],[2,3])==(removed,lost)
    print("pairings added by torso in witness",lost)
    ctr=Counter()
    for _ in range(300):
        n=R.randrange(2,7)
        A={(i,(i+1)%n) for i in range(n)}
        A.update((i,j) for i,j in product(range(n),repeat=2) if R.random()<.13)
        a,b=R.randrange(1,4),R.randrange(1,4)
        removed,lost=block(n,A,[R.randrange(n) for _ in range(a)],[R.randrange(n) for _ in range(b)])
        ctr["blocks"]+=1
        ctr["removed"]+=removed
        ctr["fixed pairing changed"]+=bool(lost)
    print(ctr)

def span(A):
    V={0}
    for a in A:V.update({x^a for x in V})
    return frozenset(V)

def test_flats():
    S=range(8)
    allspaces=set(span(A) for A in subsets(S,3))
    def trial():
        E={u:{v for v in S if R.random()<.23} for u in S}
        # Source 0, arbitrary single-vertex faults.
        X=[R.randrange(8) for _ in range(12)]
        ends=[R.randrange(1,8) for _ in X]
        G=range(len(X))
        patterns={frozenset(i for i in G if ends[i] in reach)
                  for Z in subsets(S,1) for reach in [reachable(E,{0},Z)]}
        # Test the unlabelled subroutine by choosing the first available
        # representative in each fault scenario instead of computing cuts.
        memo=set()
        keep=set()
        def visit(F,H):
            if (F,H) in memo:return
            memo.add((F,H))
            valid=frozenset(i for i in G if X[i] not in F|H)
            rep=sorted({min(P&valid) for P in patterns if P&valid})
            keep.update(rep)
            for lab in product(range(3),repeat=len(rep)):
                if any(lab):
                    U,V=[span(set(W)|{X[i] for i,j in zip(rep,lab) if j==ix})
                         for ix,W in enumerate((F,H),1)]
                    assert len(U)+len(V)>len(F)+len(H)
                    visit(U,V)
        visit(span([]),span([]))
        tests=0
        for F,H in product(allspaces,repeat=2):
            valid={i for i in G if X[i] not in F|H}
            for P in patterns:
                assert bool(P&valid)==bool(P&valid&keep)
                tests+=1
        return len(keep),tests
    got=[trial() for _ in range(200)]
    print("binary matroids, fault/flat checks, max kept",len(got),sum(n for k,n in got),
          max(k for k,n in got))

if __name__=="__main__":
    test_ports()
    test_flats()

