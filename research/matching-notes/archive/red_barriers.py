"""Section 102. General graphs, parameterized by k and d after allowed-edge filtering.

solve returns {attainable red count: original edge IDs}. The algorithm
never treats an unused edge as allowed in the barrier or deficit bounds.
Requires NetworkX for ordinary weighted matching in the auxiliary routines.
"""
from collections import Counter
from itertools import product
import networkx as nx

if __package__:
    from .red_cover import _matching
    from .barrier_tree import pieces
    from .marked_host import host
    from .odd_layers import solve as heights
else:
    from red_cover import _matching
    from barrier_tree import pieces
    from marked_host import host
    from odd_layers import solve as heights


def _bipartite(n,E):
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for u,v,c in E:
        if not G.has_edge(u,v) or c>G[u][v]['weight']:
            G.add_edge(u,v,weight=c)
    color = nx.bipartite.color(G)
    pairs = nx.max_weight_matching(G,maxcardinality=True)
    mate = {x:y for a,b in pairs for x,y in ((a,b),(b,a))}
    assert len(mate)==n
    # h[x]+h[y] >= c, equality on this maximum matching.
    q = {v:0 for v in range(n) if not color[v]}
    arcs = []
    for u,v,c in E:
        x,y = (u,v) if color[u] else (v,u)
        z = mate[x]
        arcs.append((z,y,G[x][z]['weight']-c))
    for _ in range(len(q)):
        changed = False
        for a,b,w in arcs:
            if q[b]>q[a]+w:
                q[b] = q[a]+w
                changed = True
        if not changed:
            break
    assert not changed
    h = [G[v][mate[v]]['weight']+q[mate[v]] if color[v] else -q[v]
         for v in range(n)]
    return heights(n,E,[(c,(v,)) for v,c in enumerate(h)])


def _project(E,clusters,ids,F,M,holes,stats):
    """Mark retained crossing edges with original payment witnesses."""
    col = {v:i for i,B in enumerate(clusters) for v in B}
    m = len(clusters)
    pay = {col[v] for i in F for v in E[i][:2]}
    wounded = {col[v] for v in holes}
    cross = [i for i in ids if i in M]
    degrees = Counter(col[v] for i in cross for v in E[i][:2])
    for j,B in enumerate(clusters):
        assert abs(degrees[j]-1)<=len(holes&B)
    used = set()
    marked = set()
    for i in cross:
        x,y = (col[v] for v in E[i][:2])
        if x in used or y in used:
            continue
        used.update((x,y))
        if ({x,y}&pay)-wounded:
            marked.add(i)
    bad = (set(range(m))-used)|wounded
    assert m-len(used)<=len(holes) and len(bad)<=2*len(holes)
    stats['marked'] += len(marked)
    stats['bad'] += len(bad)
    return marked,bad


def _connected(n,E,stats):
    # E consists entirely of allowed, loopless edges; the graph is connected.
    V = frozenset(range(n))
    F,covered = set(),set()
    H = nx.Graph()
    for i,(u,v,c) in enumerate(E):
        if c and covered.isdisjoint((u,v)):
            covered.update((u,v))
            F.add(i)
        if not H.has_edge(u,v) or c>H[u][v]['weight']:
            H.add_edge(u,v,weight=c)
    K = sum(H[u][v]['weight'] for u,v in nx.max_weight_matching(H,maxcardinality=True))
    M = F.union(_matching(V-covered,E,range(len(E))))
    holes = V-frozenset(v for i in M for v in E[i][:2])
    stats['k'] += K
    stats['d'] += len(holes)//2
    if not K:
        return {0:tuple(M)}
    parts = pieces(n,E)
    # Each nonsingleton cluster has a unique complementary cluster in
    # its neighboring piece. Root at the first piece, then work bottom up.
    owner = {B:i for i,(_,blocks,_) in enumerate(parts) for B in blocks if len(B)>1}
    parent = {0:None}
    order = [0]
    for i in order:
        for B in parts[i][1]:
            if len(B)>1:
                j = owner[V-B]
                if j not in parent:
                    parent[j] = i
                    order.append(j)
    assert len(order)==len(parts)
    table = {}
    for i in reversed(order):
        kind,blocks,ids = parts[i]
        stats[kind] += 1
        m = len(blocks)
        col = {v:j for j,B in enumerate(blocks) for v in B}
        near = {j:owner[V-B] for j,B in enumerate(blocks) if len(B)>1}
        children = {j:t for j,t in near.items() if t!=parent[i]}
        outside = next((j for j,t in near.items() if t==parent[i]),None)
        if kind=='bicritical':
            marks,bad = _project(E,blocks,ids,F,M,holes,stats)
            if outside is not None:
                bad.add(outside)
        else:
            assert kind=='bipartite'
            marks,bad = set(),set()
        options,first,ports = [],{},[]
        for e in ids:
            u,v,w = E[e]
            x,y = col[u],col[v]
            tails = [table[children[j],e].items() for j in (x,y) if j in children]
            if outside in (x,y):
                ports.append(e)
            first[e] = len(options)
            for selected in product(*tails):
                c = w+sum(t for t,I in selected)
                witness = (e,)+tuple(f for t,I in selected for f in I)
                options.append((x,y,c,e,witness))
            assert first[e]<len(options)
        tagged = {first[e] for e in marks}
        for target in ([None] if outside is None else ports):
            # Preserve the full graph. A tag at the parent cluster makes
            # the one chosen parent edge readable in the final cost.
            boost = K+1
            A = [(x,y,w+boost*int(e==target)) for x,y,w,e,W in options]
            stats['local calls'] += 1
            result = (_bipartite(m,A) if kind=='bipartite' else
                      host(m,A,tagged,bad))
            values = {}
            for c,Q in result.items():
                if target is not None and c<boost:
                    continue
                W = tuple(f for j in Q for f in options[j][4] if f!=target)
                price = c if target is None else c-boost-E[target][2]
                assert sum(E[f][2] for f in W)==price and 0<=price<=K
                values[price] = W
            assert values
            table[i,target] = values
    return table[0,None]


def solve(n,edges,stats=None):
    """The greedy maximal matching is taken after removing forbidden edges."""
    if not isinstance(n,int) or n<0:
        raise ValueError("expected n>=0")
    E = tuple(edges)
    if stats is None:
        stats = Counter()
    if n%2 or 2*len(E)<n:
        return {}
    if any(not (0<=x<n and 0<=y<n and c in (0,1)) for x,y,c in E):
        raise ValueError("invalid red-blue input")
    V = frozenset(range(n))
    ids = tuple(i for i,(x,y,c) in enumerate(E) if x!=y)
    if 2*len(_matching(V,E,ids))!=n:
        return {}
    allowed = {}
    H = nx.Graph()
    H.add_nodes_from(range(n))
    for x,y,c in E:
        if x==y:
            continue
        pair = min(x,y),max(x,y)
        if pair not in allowed:
            allowed[pair] = 2*len(_matching(V-{x,y},E,ids))==n-2
            if allowed[pair]:
                H.add_edge(x,y)
    out = {0:()}
    for W in nx.connected_components(H):
        pos = {v:j for j,v in enumerate(sorted(W))}
        origin = [i for i in ids if E[i][0] in W and H.has_edge(*E[i][:2])]
        D = [(pos[E[i][0]],pos[E[i][1]],E[i][2]) for i in origin]
        stats['components'] += 1
        local = _connected(len(W),D,stats)
        out = {a+b:I+tuple(origin[j] for j in J)
               for a,I in out.items() for b,J in local.items()}
    for w,M in out.items():
        assert sum(E[i][2] for i in M)==w
        assert sorted(v for i in M for v in E[i][:2])==list(range(n))
    return out


def decide(n,edges,r):
    return 0<=r<=n//2 and r in solve(n,edges)
