"""Exhaustive matching and independent cut checks for rank_cut.py."""
from collections import Counter
from itertools import product
from random import Random

from rank_cut import best_cut, layers


def all_matches(N, edges):
    adj = [[] for _ in range(N)]
    for i,(u,v,c) in enumerate(edges):
        adj[u].append((v,i))

    def visit(u,used,prefix):
        if u==N:
            yield prefix
        else:
            for v,i in adj[u]:
                if not (used>>v)&1:
                    yield from visit(u+1,used|(1<<v),prefix+(i,))
    return list(visit(0,0,()))


def feasible(N,edges,side):
    # For a fixed 0/1 cut solve the remaining potential inequalities by
    # Floyd-Warshall. This is independent of the min-cost flow routine.
    d = [[100*N+1]*(2*N) for _ in range(2*N)]
    for i in range(2*N):
        d[i][i] = 0
    for u,v,c in edges:
        v += N
        w = side[u]-side[v]
        if w<0:
            return False
        d[v][u] = min(d[v][u],c)
        d[u][v] = min(d[u][v],w-c)
    for k in range(2*N):
        for i in range(2*N):
            for j in range(2*N):
                if d[i][j]>d[i][k]+d[k][j]:
                    d[i][j] = d[i][k]+d[k][j]
        if any(d[i][i]<0 for i in range(2*N)):
            return False
    return True


def check(N,edges,stats):
    ms = all_matches(N,edges)
    cut,ans = layers(N,edges)
    stats["graphs"] += 1
    stats["matchings"] += len(ms)
    stats["targets"] += N+1
    assert set(ans)=={sum(edges[i][2] for i in M) for M in ms}
    assert all(tuple(sorted(M,key=lambda i:edges[i][0])) in ms for M in ans.values())
    if not ms:
        assert cut is None
        return
    assert cut is not None
    stats["has_pm"] += 1
    a,b = min(ans),max(ans)
    assert b-a<=cut.k
    if b-a<cut.k:
        stats["strict"]+=1
    assert feasible(N,edges,cut.side)
    if N<=5:
        for side in product((0,1),repeat=2*N):
            if b-a<=sum(side[:N])-sum(side[N:])<cut.k:
                assert not feasible(N,edges,side)
        stats["cut_checks"]+=1
    for M in ms:
        assert sum(cut.side[edges[i][0]]-cut.side[N+edges[i][1]] for i in M)==cut.k
        assert sum(cut.labels[i] for i in M)+cut.offset==sum(edges[i][2] for i in M)


def main():
    stats = Counter()
    check(0,[],stats)
    for N in (1,2,3):
        for codes in product((None,0,1),repeat=N*N):
            edges = [(i//N,i%N,c) for i,c in enumerate(codes) if c is not None]
            check(N,edges,stats)
    rng = Random(2026121301)
    for N in range(4,8):
        for _ in range(30):
            e = [(i,j,rng.randrange(2)) for i,j in product(range(N),repeat=2)
                 if i==j or not rng.randrange(4)]
            e += [(u,v,1-c) for u,v,c in e if rng.randrange(8)==0]
            check(N,e,stats)
    print(stats)
    for N in (4,6):
        e = [(i,j,int(i==j)) for i,j in product(range(N),repeat=2)]
        cut,ans = layers(N,e)
        assert cut.k==N and set(ans)==set(range(N+1))-{N-1}
        print("diagonal red",N,cut.k,sorted(ans))
    # One red row can be absorbed in the constant, the upper-left exceptions remain.
    N = 20
    e = [(i,j,int(i==N-1 or (i==j and i<3))) for i,j in product(range(N),repeat=2)]
    cut = best_cut(N,e)
    assert cut.k==3 and cut.offset==1
    print("20+20 complete, cut rank",cut.k,"offset",cut.offset)


if __name__ == "__main__":
    main()
