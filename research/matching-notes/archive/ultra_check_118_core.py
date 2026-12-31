"""Verify the unclosed core by enumerating alternating cycles and their disjoint unions."""
from itertools import combinations, product
from collections import Counter
from random import Random
import odd_permutation as op

stats=Counter()

def source(n,E):
    # All matchings covering both or neither endpoint of each prescribed group.
    for size in range(n//2+1):
        for ids in combinations(range(len(E)),size):
            mask={x for e in ids for x in E[e][:2]}
            if len(mask)==2*size and all((x^1) in mask for x in mask):
                yield ids

def cycles(h,A,B):
    adj=[[[] for _ in range(h)] for _ in range(2)]
    for col,edges in enumerate((A,B)):
        for u,v in edges:
            adj[col][u].append(v)
            adj[col][v].append(u)
        assert max(map(len,adj[col]))<=2
        seen=set()
        for v in range(h):
            if v not in seen:
                X={v}
                todo=[v]
                while todo:
                    u=todo.pop()
                    for w in adj[col][u]:
                        if w not in X:
                            X.add(w)
                            todo.append(w)
                assert 1<=len(X)<=4 and sum(len(adj[col][x]) for x in X)==2*(len(X)-1)
                seen|=X
    # At the smallest vertex the first selected edge is from A.
    for root in range(h):
        stack=[(root,0,{root},frozenset())]
        while stack:
            u,c,V,R=stack.pop()
            for v in adj[c][u]:
                if v==root and c==1:
                    yield frozenset(V),R
                elif v>root and v not in V:
                    T=R if c else R|{tuple(sorted((u,v)))}
                    stack.append((v,1-c,V|{v},T))

def parity(order,kept):
    pos=[j for j,v in enumerate(order) if v in kept]
    return bool(pos) and all((b-a)%2==1 for a,b in zip(pos,pos[1:]+[pos[0]+len(order)]))

def must_reject(fn,*args):
    try: fn(*args)
    except ValueError: return
    raise AssertionError((fn,args))

def check(n,E,full=False):
    if len(set(x for u,v,c in E for x in (u,v)))<n:
        return
    stats['input graphs']+=1
    C=op.build(n,iter(E),0)
    w=2*C.q+1
    assert C.h==n*w+1 and C.h%2 and len(C.ports)==len(set(C.ports))==len(E)
    assert set(C.A).isdisjoint(C.B)
    for (u,v,c),(a,b) in zip(E,C.ports):
        assert {a//w,b//w}=={u,v}
        assert a%w%2==b%w%2==0
        assert 2*C.q-(a%w+b%w)//2==C.q+c
    assert len({a for e in C.ports for a in e})==2*len(E)
    all_cycles=list(cycles(C.h,C.A,C.B))
    stats['simple alternating cycles']+=len(all_cycles)
    results={}
    stack=[(0,frozenset(),frozenset())]
    while stack:
        first,S,R=stack.pop()
        chosen=tuple(i for i,p in enumerate(C.ports) if p in R)
        assert chosen not in results and C.h-1 not in S
        results[chosen]=S
        for j in range(first,len(all_cycles)):
            V,T=all_cycles[j]
            if S.isdisjoint(V):
                stack.append((j+1,S|V,R|T))
    assert len(set(results.values()))==len(results)
    assert set(results)==set(source(n,E))
    stats['all core solutions']+=len(results)
    for ids,S in results.items():
        assert len(S)==(2*C.q+2)*len(ids)+2*sum(E[i][2] for i in ids)
    for r in range(n//2+1):
        stats['targets']+=1
        G=op.build(n,E,r)
        assert (G.h,G.A,G.B,G.ports)==(C.h,C.A,C.B,C.ports)
        wanted={I for I in results if len(I)==n//2 and sum(E[i][2] for i in I)==r}
        assert wanted=={I for I,S in results.items() if len(S)==G.t}
        for I in wanted:
            assert G.lift_core(reversed(I))==results[I]
        stats['target solutions']+=len(wanted)
        if full:
            pi,k=G.permutation()
            D=len(pi)
            assert D%2 and sorted(pi)==list(range(D)) and k==D-G.t and k>0
            assert all((pi[i]-pi[i-1])%D not in (1,D-1) for i in range(D))
            stats['expanded targets']+=1
            recovered=set()
            for I in sorted(wanted):
                K=G.lift(I)
                L=set(K)
                assert len(K)==len(L)==k
                assert parity(range(D),L) and parity(pi,L)
                assert G.project(iter(reversed(K)))==I
                assert K not in recovered
                recovered.add(K)
                if stats['roundtrips']<10:
                    must_reject(G.project,K[1:])
                    must_reject(G.project,K[:-1]+(K[0],))
                    must_reject(G.project,K[:-1]+(D,))
                    # Replace exactly one kept position so a run becomes odd.
                    out=next(u for u in K if (u+1)%D in L and (u-1)%D in L)
                    add=next(u for u in range(D) if u not in L)
                    must_reject(G.project,(L-{out})|{add})
                stats['roundtrips']+=1

def run():
    for n in (2,4):
        edges=list(combinations(range(n),2))
        for coloring in product((-1,0,1),repeat=len(edges)):
            check(n,[(u,v,c) for (u,v),c in zip(edges,coloring) if c>=0])
    for m in range(1,8):
        for colors in product((0,1),repeat=m):
            check(2,[(j%2,1-j%2,c) for j,c in enumerate(colors)],m<=3)
    check(4,[(0,1,1),(1,0,1),(0,3,0),(2,3,0),(3,2,0),(1,2,1)],True)
    check(6,[(0,1,1),(2,0,0),(2,1,1),(3,4,0),(5,3,1),(4,5,0)],True)
    rng=Random(118)
    for n in (4,6,8,10):
        for j in range(75):
            E=[(i,i+1,rng.randrange(2)) for i in range(0,n,2)]
            E.extend(tuple(rng.sample(range(n),2))+(rng.randrange(2),) for _ in range(rng.randrange(1,9)))
            rng.shuffle(E)
            check(n,E,j<2)
    for args in [(0,[],0),(3,[(0,1,1)],0),(1<<65,[],0),(4,[(0,1,0)]*2,0),
                 (2,[(1,1,1)],1),(2,[(1,0,5)],0),(2,[(1,0,0)],2)]:
        must_reject(op.build,*args)
    print(dict(stats))

if __name__=='__main__':
    run()

