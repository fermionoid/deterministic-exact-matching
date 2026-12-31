"""Exhaustive checks for the central-weight reduction, including allowed edges."""
from collections import Counter
from itertools import combinations,product
from random import Random
import sys
from half_ring import build


def list_pm(n,E):
    adj = [[] for _ in range(n)]
    for i,(u,v,w) in enumerate(E):
        adj[u].append((v,w,i))
        adj[v].append((u,w,i))
    def dfs(free):
        if not free:
            yield (),0
            return
        low = free&-free
        u = low.bit_length()-1
        for v,w,e in adj[u]:
            if free&(1<<v):
                for M,k in dfs(free^low^(1<<v)):
                    yield (e,)+M,w+k
    return dfs((1<<n)-1)


def verify(n,E,r,count,sides=None):
    G = build(n,E,r,sides)
    k,C = G.k,G.chords
    assert 2*G.target==k
    assert all(w>=2 for w in G.steps)
    assert len({x for a in C for x in a})==2*len(C)
    assert all(1<v-u<2*k-1 for u,v in C)
    if sides is not None:
        assert all((v-u)%2 for u,v in C)
    # Solve independently on the weighted cycle, with all chord choices.
    h = len(G.steps)
    label = {x+b:2*i+b for i,x in enumerate(G.starts) for b in range(2)}
    W = [(i,(i+1)%(2*h),G.steps[i//2] if i%2 else 0) for i in range(2*h)]
    W += [(label[x],label[y],1) for x,y in C]
    allowed,solutions = set(),[]
    for M,t in list_pm(2*h,W):
        count['weighted PMs'] += 1
        allowed.update(M)
        if t==G.target:
            indices = sorted(i-2*h for i in M if i>=2*h)
            solutions.append(G.complete(indices))
    assert len(allowed)==len(W)
    original = {tuple(sorted(M)) for M,t in list_pm(n,E) if t==r}
    assert len(solutions)==len(original),(n,E,r,G,len(solutions),original)
    assert {G.project(M) for M in solutions}==original
    assert {G.lift(M) for M in original}==set(solutions)
    count['witnesses'] += len(solutions)
    count['graphs and targets'] += 1
    count['allowed chords'] += len(C)
    if sides is not None:
        count['bipartite'] += 1
    # Check the expanded red graph without contracting paths.
    graph = tuple(G.edges())
    assert all((i,(i+1)%(2*k),i%2)==e for i,e in enumerate(graph[:2*k]))
    red = [[] for _ in range(2*k)]
    for u,v,w in graph:
        if w:
            red[u].append(v)
            red[v].append(u)
    seen = set()
    for x in range(2*k):
        if x not in seen:
            comp = [x]
            seen.add(x)
            for y in comp:
                for z in red[y]:
                    if z not in seen:
                        seen.add(z)
                        comp.append(z)
            assert sorted(len(red[y]) for y in comp) in ([1,1],[1,1,2,2])
            count['P'+str(len(comp))] += 1


def main(full):
    rng = Random(703)
    count = Counter()
    for n in (2,4):
        for v in product(range(3),repeat=n*(n-1)//2):
            E = [(x,y,w-1) for (x,y),w in zip(combinations(range(n),2),v) if w]
            if len({x for e in E for x in e[:2]})!=n or (not full and len(E)>3):
                continue
            for r in range(n//2+1):
                verify(n,E,r,count)
    for n in (2,4,6,8):
        h = n//2
        for _ in range(12 if full else 2):
            E = [(i,i+h,rng.randrange(2)) for i in range(h)]
            E += [(rng.randrange(h),h+rng.randrange(h),rng.randrange(2))
                  for i in range(rng.randrange(1,4))]
            for r in range(h+1):
                verify(n,E,r,count,[0]*h+[1]*h)
    print(dict(count))


if __name__=='__main__':
    main('--full' in sys.argv)
