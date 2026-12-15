"""Round 90. Vertex demands on every labelled loopless four-vertex digraph."""
from itertools import permutations


def paths(adj,s,t,seen=()):
    if s==t:
        yield seen+(s,)
    else:
        for v in adj[s]:
            if v!=s and v not in seen:
                yield from paths(adj,v,t,seen+(s,))


def check(n):
    arcs=list(permutations(range(n),2))
    all_verts=set(range(n))
    stats=[0]*5
    for mask in range(1<<len(arcs)):
        stats[0]+=1
        adj=[[] for _ in range(n)]
        for i,(u,v) in enumerate(arcs):
            if mask>>i&1:
                adj[u].append(v)
        routes={(s,t):list(paths(adj,s,t)) for s in range(n) for t in range(n)}
        meet={p:all_verts.intersection(*(set(r) for r in rs)) for p,rs in routes.items()}
        D={p:meet[p] for p in routes if routes[p]}
        stats[1]+=len(D)
        bad={p:set() for p in D}
        for p,(s,t) in enumerate(D):
            first=(s,t)
            base=[u for u in routes[first][0] if u in D[first]]
            assert all([u for u in r if u in D[first]]==base for r in routes[first])
            idx={v:i for i,v in enumerate(base)}
            for second in D:
                u,v=second
                cut=D[first]&D[second]&meet[s,v]&meet[u,t]
                def two(P,Q):
                    return any(set(x).isdisjoint(y) for x in routes[P] for y in routes[Q])
                assert bool(cut) == (not two(first,second) and not two((s,v),(u,t)))
                if not cut:
                    continue
                bad[first].add(second)
                stats[2]+=1
                assert cut == D[first]&D[second]
                spans=set()
                for r in routes[second]:
                    stats[3]+=1
                    seq=tuple(idx[x] for x in r if x in idx)
                    assert seq and seq==tuple(range(seq[0],seq[-1]+1))
                    spans.add(seq)
                actual=tuple(i for i,x in enumerate(base) if x in cut)
                assert actual in spans
        # Enumerate every clique of mutually failing requests and test the
        # common-dominator statement for each choice of the anchor.
        def grow(used,choices):
            if len(used)>=3:
                stats[4]+=1
                for anchor in used:
                    order=tuple(x for x in routes[anchor][0] if x in D[anchor])
                    spans=[[i for i,x in enumerate(order) if x in D[q]] for q in used]
                    need,last=0,-1
                    for it in sorted(spans,key=lambda z:z[-1]):
                        if it[0]>last:
                            need+=1
                            last=it[-1]
                    assert need<=2
            while choices:
                u=choices.pop()
                grow(used+[u],choices & bad[u])
        grow([],set(D))
    print("graphs, reachable demands, failing ordered pairs incl diagonal, paths, cliques", stats)


if __name__=="__main__":
    check(4)

