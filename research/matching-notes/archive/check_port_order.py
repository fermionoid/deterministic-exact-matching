"""Search for cycles in the direct single-port dependency graph."""
from itertools import combinations
from verify_port_peel import barriers, oracle
from collections import Counter
from random import Random


def run(V, E, stats):
    M = oracle(V,E)
    if not all(M(V-{x,y}) for x,y in combinations(V,2)):
        return
    b = barriers(V,E)
    if not b:
        return
    stats['graph'] += 1
    for y in V:
        adj = {}
        for x in V-{y}:
            adj[x] = {}
            for A,P,R in b.get((x,y),()):
                for p in R:
                    if not M((A-{x})|{p}):
                        continue
                    stats['arc'] += 1
                    for B,Q,S in b.get((p,y),()):
                        stats['next'] += 1
                        if A < B:
                            stats['nested'] += 1
                        elif x in B:
                            stats['x in B'] += 1
                        elif x in Q:
                            stats['x in Q'] += 1
                        else:
                            stats['other'] += 1
                    adj[x][p] = (A,P)
        done = set()
        def dfs(x,stack):
            if x in done:
                return
            if x in stack:
                cyc = stack[stack.index(x):]+[x]
                print("cycle",cyc,[(i,j,adj[i][j]) for i,j in zip(cyc,cyc[1:])],"root",y,E,stats,flush=True)
                raise ValueError
            for p in adj[x]:
                dfs(p,stack+[x])
            done.add(x)
        for x in adj:
            dfs(x,[])


def test():
    rng = Random(139)
    stats = Counter()
    for n in (8,10,12,14):
        V = frozenset(range(n))
        for i in range(350):
            pool = list(combinations(V,2))
            rng.shuffle(pool)
            E = [(x,y,0) for x,y in pool]
            for x,y in pool:
                if any(sum(t in e[:2] for e in E) <= 3 for t in (x,y)):
                    continue
                F = [e for e in E if e[:2]!=(x,y)]
                M = oracle(V,F)
                if all(M(V-{x,y}) for x,y in combinations(V,2)):
                    E = F
            run(V,E,stats)
        print(n,stats,flush=True)


if __name__ == "__main__":
    test()
