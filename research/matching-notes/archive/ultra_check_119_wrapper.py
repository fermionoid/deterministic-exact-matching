"""Test reduce_graph including the two trivial replacements and original edge indices."""
from collections import Counter
from itertools import combinations,product
from random import Random
from odd_permutation import reduce_graph
from ultra_check_118_core import cycles, parity
stats=Counter()

def reject(fn,*args):
    try: fn(*args)
    except ValueError: return
    raise AssertionError('bad data accepted')

def compressed(C):
    # Enumerate choices on both core forests without using lift/project/recover.
    Q=list(cycles(C.h,C.A,C.B))
    todo=[(0,frozenset(),frozenset())]
    result={}
    while todo:
        ix,S,E=todo.pop()
        if len(S)==C.t:
            ids=tuple(i for i,e in enumerate(C.ports) if e in E)
            assert ids not in result
            result[ids]=S
        elif len(S)<C.t:
            for j in range(ix,len(Q)):
                T,F=Q[j]
                if not S&T:
                    todo.append((j+1,S|T,E|F))
    return result

def check(n,E,r,expand=False):
    G=reduce_graph(n,(iter(e) for e in E),r)
    C=G.instance
    source=set()
    if n%2==0 and n<=2*len(E):
        for T in combinations(range(len(E)),n//2):
            if len({v for i in T for v in E[i][:2]})==n and sum(E[i][2] for i in T)==r:
                source.add(T)
    kept=tuple(i for i,(a,b,c) in enumerate(E) if a!=b)
    assert G.original_ids==(() if G.trivial else kept)
    sol=compressed(C)
    pairs={}
    for J,S in sol.items():
        I=() if G.trivial else tuple(kept[i] for i in J)
        assert I not in pairs
        pairs[I]=S
    assert set(pairs)==source,(n,E,r,source,pairs)
    stats['graphs']+=1
    stats['trivial']+=G.trivial
    stats['trivial yes']+=int(G.trivial and bool(source))
    stats['solutions']+=len(source)
    stats['has loops']+=len(kept)<len(E)
    if not source:
        reject(G.lift,())
    if G.trivial:
        reject(G.lift,(0,))
    for j,e in enumerate(E):
        if e[0]==e[1]:
            reject(G.lift,(j,))
    if not expand:
        return
    U,V=C.orders()
    pi,k=G.permutation()
    D=len(U)
    assert k==D-C.t and k%2==1 and D%2==1
    assert all(U[x]==y for x,y in zip(pi,V)) and len(pi)==D
    assert all((v-pi[i-1])%D not in (1,D-1) for i,v in enumerate(pi))
    stats['expanded']+=1
    if not source:
        reject(G.project,range(k))
    for I in source:
        K=G.lift(reversed(I))
        assert tuple(j for j,v in enumerate(U) if v not in pairs[I])==K
        assert len(K)==k and parity(pi,set(K)) and parity(range(D),set(K))
        assert G.project(reversed(K))==I
        reject(G.project,K[:-1]+(K[0],))
        if I:
            reject(G.lift,I+(I[0],))
        stats['roundtrips']+=1

if __name__=='__main__':
    for n in range(5):
        edge_list=list(combinations(range(n),2))
        for choice in product((-1,0,1),repeat=len(edge_list)):
            E=[(u,v,c) for (u,v),c in zip(edge_list,choice) if c>=0]
            E=[(j,j,j%2) for j in range(n)]+E
            for r in range(-1,n//2+2):
                check(n,E,r,stats['graphs']%221==0)
    rng=Random(119)
    for n in (2,4,6,8):
        for j in range(50):
            E=[(i,i+1,0) for i in range(0,n,2)]+[(0,0,1),(1,0,0),(0,1,1)]
            E.extend((rng.randrange(n),rng.randrange(n),rng.randrange(2)) for _ in range(5))
            rng.shuffle(E)
            check(n,E,rng.randrange(n//2+1),j==0)
    for args in [(0,[],0),(0,[],1),(0,[],-1),(1,[(0,0,1)],0),
                 (1<<65,[(0,0,0)],0),(4,[(0,1,0),(0,1,1),(2,2,1)],0),
                 (2,[(0,0,1),(0,1,0)],0),(2,[(1,0,0),(1,1,0),(0,1,0)],0),
                 (4,[(0,1,0),(2,3,0)],1<<100)]:
        check(*args,expand=True)
    for args in [(-1,[],0),(1,[(2,0,0)],1),(0,[(0,0,0)],0),
                 (4,[(3,3,2)],0),(1,[(0,0,0,0)],0)]:
        reject(reduce_graph,*args)
    print(dict(stats))

