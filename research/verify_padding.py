"""Check the even-slice embedding by independent subset enumeration."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random

import networkx as nx

from degree_padding import pad, sizes


def reference(n,edges,gate=frozenset()):
    """One witness per cost and gate count, plus the union of all supports."""
    adj = [[] for v in range(n)]
    for i,(a,b,w) in enumerate(edges):
        adj[a].append((b,w,i))
        adj[b].append((a,w,i))

    @lru_cache(None)
    def search(A):
        if not A:
            return {(0,0):()}, 0
        u = min((v for v in range(n) if A>>v&1),
                key=lambda v: sum(A>>w&1 for w,_,_ in adj[v]))
        table = {}
        union = 0
        for v,w,i in adj[u]:
            if A>>v&1:
                previous,seen = search(A^(1<<u)^(1<<v))
                if previous:
                    union |= seen | (1<<i)
                for (cost,g),M in previous.items():
                    table.setdefault((cost+w,g+int(i in gate)),(i,)+M)
        return table,union

    result,seen = search((1<<n)-1)
    states = search.cache_info().currsize
    search.cache_clear()
    return result,seen,states


def audit(n,E,m,left):
    old,_,_ = reference(n,E)
    if not old:
        return Counter(no_base=1)
    plan = pad(n,E,m,left)
    edges = plan.edges
    G = nx.Graph()
    G.add_nodes_from(range(plan.n))
    G.add_edges_from((x,y) for x,y,w in edges)
    assert len(edges)==G.number_of_edges() and nx.number_of_selfloops(G)==0
    assert min(dict(G.degree()).values())==m and nx.is_connected(G)
    if plan.left is not None:
        assert len(plan.left)*2==plan.n
        assert all((x in plan.left)!=(y in plan.left) for x,y in G.edges)
    for i in range(plan.n):
        H = G.copy()
        H.remove_node(i)
        assert nx.is_connected(H)
    cnt = Counter(embedded=1,order_max=plan.n)
    table,used,states = reference(plan.n,edges,plan.gate)
    assert used==(1<<len(edges))-1
    assert all(gate==cost%2 for cost,gate in table)
    assert {x for x,g in table if not g}=={2*x for x,g in old}
    for (x,g),M in table.items():
        if g:
            cnt["odd"]+=1
            continue
        projected = plan.recover(M)
        assert sum(E[i][2] for i in projected)*2==x
        cnt["even"]+=1
    for M in old.values():
        assert set(plan.recover(plan.lift(M)))==set(M)
    cnt["covered_edges"] += len(edges)
    cnt["states"] += states
    assert all(nx.is_perfect_matching(G,{tuple(edges[j][:2]) for j in plan.lift(M)})
               for M in old.values())
    return cnt


def example(name,seed):
    if name=="general":
        E = []
        for v,w in combinations(range(4),2):
            if seed%3:
                E.append((v,w,seed%3-1))
            seed //= 3
        return 4,E,2,None
    if name=="bipartite":
        E = []
        for u in (0,1):
            for v in (2,3):
                E.extend((u,v,w) for w in (0,1) if seed>>w&1)
                seed//=4
        return 4,E,2,{0,1}
    if name in ("random","board"):
        rng = Random(seed+5231113)
        E = [(i,i+1,rng.randrange(2)) for i in (0,2,4)]
        pairs = [(u,v) for u,v in combinations(range(6),2) if name=="random" or (u^v)%2]
        for _ in range(rng.randrange(3,7)):
            u,v = rng.choice(pairs)
            E.append((u,v,rng.randrange(2)))
        return 6,E,2,None if name=="random" else {0,2,4}
    raise ValueError(name)


def run(family,start,stop):
    stats = Counter()
    for i in range(start,stop):
        record = audit(*example(family,i))
        stats["max_order"]=max(stats["max_order"],record.pop("order_max",0))
        stats.update(record)
        stats["cases"] += 1
    return dict(stats),{}


def check():
    for n in (0,2,44,1000):
        for exponent in (1,2,5,13):
            for bip in (False,True):
                s=sizes(n,n*n,exponent,bip)
                assert s["scale"]==s["order"]//(2 if bip else 1)
                assert s["scale"]-2*s["degree"]==s["twice_gap"]
                assert s["twice_gap"]**exponent <= s["scale"] or not n
    for name in ("general","bipartite"):
        n,E,m,left=example(name,0)
        try:
            pad(n,E,m,left)
        except ValueError:
            continue
        raise AssertionError("a base without a perfect matching was accepted")
    # The chord is disallowed in the old graph but available after padding.
    H=[(0,1,0),(2,3,1),(0,2,1)]
    assert reference(4,H)[1]==3
    assert audit(4,H,2,None)["covered_edges"]>0
    return True


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--full",action="store_true")
    arg=parser.parse_args()
    print("symbolic order checks",check())
    for name,n in (("general",729),("bipartite",256),("random",200),("board",200)):
        print(name,run(name,0 if arg.full else n-2,n)[0])
