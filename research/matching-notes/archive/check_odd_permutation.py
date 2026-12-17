"""Direct checks of the two odd circle construction, Python 3.11, assertions on."""
from odd_permutation import build, close_forests, edge, reduce_graph
from itertools import combinations, product
from collections import Counter
from random import Random


def all_pm(n, edges):
    adj = [[] for _ in range(n)]
    for i, (a,b) in enumerate(edges):
        adj[a].append((b,i))
        adj[b].append((a,i))

    def dfs(taken):
        if len(taken) == n:
            yield ()
            return
        best = None
        for v, row in enumerate(adj):
            if v in taken:
                continue
            free = [(u,i) for u,i in row if u not in taken]
            if not free:
                return
            if best is None or len(free) < len(best[1]):
                best = (v,free)
                if len(free)==1:
                    break
        v, row = best
        for u,i in row:
            for rest in dfs(taken | {v,u}):
                yield tuple(sorted((i,)+rest))
    yield from dfs(set())


def direct(I):
    h, E = I.h, I.edges
    edges = [(x,h+x) for x in range(h)]+list(I.A)+[(x+h,y+h) for x,y in I.B]
    truth = {m for m in all_pm(I.n, [e[:2] for e in E]) if sum(E[i][2] for i in m)==I.target}
    recovered = Counter()
    for M in all_pm(2*h,edges):
        stats["core_PM"] += 1
        K = {i for i in M if i < h}
        if h-len(K)!=I.t:
            continue
        j = I.recover(edges[i] for i in M if i >= h)
        assert I.lift_core(j) == set(range(h))-K
        recovered[j] += 1
    assert recovered == Counter(truth)
    stats["targets"] += 1
    stats["solutions"] += len(truth)
    return truth


def adjacency(X):
    return {edge(x,y) for x,y in zip(X,X[1:]+X[:1])}


def good(order, K):
    ids = [i for i,x in enumerate(order) if x in K]
    return all((j-i)%2 for i,j in zip(ids,ids[1:]+[ids[0]+len(order)]))


def check_lift(I, truth):
    pi, k = I.permutation()
    n = len(pi)
    A, B = range(n), list(pi)
    assert sorted(B)==list(A) and not adjacency(list(A))&adjacency(B)
    assert n%2 and k%2 and k==n-I.t
    for m in truth:
        K=set(I.lift(m))
        assert len(K)==k and good(A,K) and good(pi,K)
        assert I.project(K) == m
        stats["roundtrip"] += 1
    stats["orders"] += 1
    stats["max_D"] = max(stats["max_D"],n)


def compare_short(h, A, B, t):
    U,V = close_forests(h, A, B, t)
    n = len(U)
    assert sorted(U)==sorted(V)==list(range(n))
    assert adjacency(U)&adjacency(V)==set(A)&set(B)
    steps = []
    for c, X in enumerate((U,V)):
        nbr = [[] for _ in range(n)]
        for x,y in adjacency(X):
            nbr[x].append(y)
            nbr[y].append(x)
        steps.append(nbr)
    # Search *all* alternating closed walks that start at a new point,
    # not just alternating cycles used in a legal matching.
    for start in range(h,n):
        fr = {start}
        for j in range(t):
            fr = {v for w in fr for v in steps[j%2][w]}
            if j%2:
                assert start not in fr
        stats["walk_starts"] += 1
    stats["small_forest_pairs"] += 1


def main():
    rng=Random(194754022)
    n=4
    pairs = list(combinations(range(n),2))
    for j,C in enumerate(product((-1,0,1),repeat=len(pairs))):
        E=[(u,v,c) for (u,v),c in zip(pairs,C) if c>=0]
        if len({x for u,v,w in E for x in (u,v)})<n:
            continue
        for r in range(3):
            I=build(n,E,r)
            R=direct(I)
            if j%41==0:
                check_lift(I,R)
    for n in (2,4,6,8):
        for j in range(12):
            E=[(i,i+1,rng.randrange(2)) for i in range(0,n,2)]
            E.extend((*rng.sample(range(n),2), rng.randrange(2)) for _ in range(rng.randrange(1,6)))
            for r in range(n//2+1):
                I=build(n,E,r)
                R=direct(I)
                if j==0:
                    check_lift(I,R)
    forests = [list(v) for k in range(3) for v in combinations(list(combinations(range(3),2)),k)]
    for A,B in product(forests, repeat=2):
        compare_short(3,A,B,4)
    for _ in range(10):
        h=9
        X,Y=(rng.sample(range(h),h) for _ in range(2))
        A,B=([edge(x,y) for x,y in zip(L,L[1:]) if rng.randrange(3)] for L in (X,Y))
        compare_short(h,A,B,rng.randint(6,24))
    for n,E,r,M in [
          (0,[],0,()), (0,[],1,None), (3,[(0,1,0),(1,2,1)],1,None),
          (1<<85,[(0,1,0)],0,None), (2,[(0,1,0)],1<<70,None),
          (2,[(0,0,1),(1,0,1),(1,1,0),(0,1,0)],1,(1,)),
          (4,[(1,1,1),(1,0,1),(0,1,1),(2,2,0),(2,3,0)],1,(2,4))]:
        R = reduce_graph(n, iter(E), r)
        order, k = R.permutation()
        if M is None:
            assert R.trivial and R.instance.target == 1
            try:
                R.lift(())
            except ValueError:
                pass
            else:
                raise AssertionError("unexpected trivial lift")
        else:
            K = R.lift(M)
            assert len(K)==k and good(range(len(order)),set(K)) and good(order,set(K))
            assert R.project(K)==M
        stats["wrappers"]+=1
    print(dict(stats))

if __name__ == '__main__':
    stats = Counter()
    main()
