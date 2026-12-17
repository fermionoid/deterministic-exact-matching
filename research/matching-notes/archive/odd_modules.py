"""Section 96. Bipartite free interiors, small local spectra.

Uses NetworkX 3.2.1 for ordinary weighted matching. The reference LP backend
is the exact simplex in triangle_layers, not a worst-case polynomial LP.
"""
from collections import Counter
from functools import lru_cache
import networkx as nx
if __package__:
    from .triangle_layers import _simplex, choices
    from .odd_layers import solve as layers
    from .unweighted import maximum
else:
    from triangle_layers import _simplex, choices
    from odd_layers import solve as layers
    from unweighted import maximum


def _max(n,E,profit,removed=()):
    graph = nx.Graph()
    graph.add_nodes_from(v for v in range(n) if v not in removed)
    for i,(u,v,w) in enumerate(E):
        if u==v or u in removed or v in removed:
            continue
        score = profit(i)
        if not graph.has_edge(u,v) or score>graph[u][v]['weight']:
            graph.add_edge(u,v,weight=score)
    M = nx.max_weight_matching(graph,maxcardinality=True)
    if 2*len(M)!=len(graph):
        return None
    return sum(graph[u][v]['weight'] for u,v in M)


def parameters(n,E,modules):
    """Verify hypotheses against the actual set of perfect matchings."""
    k = _max(n,E,lambda i:E[i][2])
    if k is None:
        return None
    vs = []
    used = set()
    for I in modules:
        if used.intersection(I) or any(i<0 or i>=len(E) for i in I):
            raise ValueError("modules must have disjoint valid edge IDs")
        used.update(I)
        V = frozenset(u for i in I for u in E[i][:2])
        if len(V)%2==0 or any(E[i][0]==E[i][1] for i in I):
            raise ValueError("each module must have odd order and no loops")
        G = nx.Graph()
        G.add_edges_from(E[i][:2] for i in I if not E[i][2])
        if not nx.is_bipartite(G):
            raise ValueError("reference solver requires bipartite free interiors")
        for i in I:
            u,v,w = E[i]
            if w:
                bound = _max(n,E,lambda j:-int(j in I),(u,v))
                if bound is not None and 1-bound<len(V)//2:
                    raise ValueError("a positive edge can occur without local saturation")
        vs.append(V)
    L = sum(len(V)//2 for V in vs)+_max(n,E,lambda i:-int(i in used))
    return k,L,vs


def _menus(E,I,V):
    """One local witness per attainable value, for each possible exit."""
    @lru_cache(None)
    def opt(A):
        if not A:
            return {0:()}
        x = min(A)
        ans = {}
        for i in I:
            u,v,w = E[i]
            if x in (u,v) and u in A and v in A:
                for cost,ids in opt(A-{u,v}).items():
                    ans[cost+w] = ids+(i,)
        return ans
    return {v:tuple(opt(V-{v}).items()) for v in V}


def solve(n,edges,modules,stats=None):
    E = tuple(edges)
    if any(not isinstance(c,int) or c<0 for _,_,c in E):
        raise ValueError("expected nonnegative integer costs")
    modules = tuple(frozenset(I) for I in modules)
    params = parameters(n,E,modules)
    if params is None:
        return {}
    k,L,vs = params
    if stats is None:
        stats = Counter()
    stats.update({'maximum':k,'deficit':L})
    U = [_menus(E,I,V) for I,V in zip(modules,vs)]
    copies = [[] for v in range(n)]
    original = []
    p = n
    paid = set()
    for j,V in enumerate(vs):
        for v in sorted(V):
            copies[v].append(p)
            original.append((v,j))
            p += 1
        paid.update(modules[j])
    J = [(u,v,w,(i,)) for i,(u,v,w) in enumerate(E) if i not in paid and u!=v]
    for v,row in enumerate(copies):
        for _ in row:
            J.extend((u,p,0,()) for u in [v]+row)
            p += 1
    out = {}
    # Empty and fully saturated cases can be processed by one coloring.
    cases = ([frozenset(range(len(vs)))] if not L else
             [frozenset()] if not k else choices(len(vs),k+L))
    for contract in cases:
        stats['branches'] += 1
        groups = {}
        menu = {v:((0,()),) for v in range(p)}
        where = {v:v for v in range(p)}
        local = {}
        for i,(v,j) in enumerate(original,n):
            local[j,v] = i
            if j in contract:
                where[i] = groups.setdefault(j,i)
                menu[i] = U[j][v]
        index = {v:i for i,v in enumerate(sorted(set(where.values())))}
        size = len(index)
        def dest(u):
            return index[where[u]]
        F = []
        tag = []
        for u,v,w,ids in J:
            for a,A in menu[u]:
                for b,B in menu[v]:
                    F.append((dest(u),dest(v),w+a+b))
                    tag.append(ids+A+B)
        for j,I in enumerate(modules):
            if j not in contract:
                for i in I:
                    u,v,w = E[i]
                    if w==0:
                        F.append((dest(local[j,u]),dest(local[j,v]),0))
                        tag.append((i,))
        if 2*len(maximum(size,F))!=size:
            continue
        R = 8*(size+1)*(1+max((c for _,_,c in F),default=0))
        y,z,x = _simplex(size,F,[],R)
        assert not z and all(h.denominator==1 for h in y)
        assert all(y[u]+y[v]>=2*w for u,v,w in F)
        stats['largest layer budget'] = max(stats['largest layer budget'],int(sum(y)))
        table = layers(size,[(u,v,2*w) for u,v,w in F],
                       [(int(h),[v]) for v,h in enumerate(y)])
        for cost,ids in table.items():
            M = tuple(i for e in ids for i in tag[e])
            assert sorted(v for i in M for v in E[i][:2])==list(range(n))
            assert sum(2*E[i][2] for i in M)==cost
            out[cost//2] = M
    return out
