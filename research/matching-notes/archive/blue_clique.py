"""Section 49. General graph with an exposable blue clique.

The supplied clique L has blue edges only. Each component outside it
must be monochromatic, and each clique vertex can use a clique edge in
some perfect matching. Raises ValueError outside the structural promise.
Uses NetworkX for ordinary weighted matching only. All returned matchings
are tuples of original edge IDs, including the pairs completing L.
"""
from itertools import combinations
from functools import lru_cache

import networkx as nx


def _parts(A,B,E):
    """Symmetric difference as edge-ordered paths, then cycles."""
    active = set(A^B)
    inc = {}
    for e in active:
        for x in E[e][:2]:
            inc.setdefault(x,[]).append(e)
    for start in sorted(inc,key=lambda x:(len(inc[x]),x)):
        if not any(e in active for e in inc[start]):
            continue
        x = start
        path = []
        while True:
            e = next((i for i in inc[x] if i in active),None)
            if e is None:
                break
            active.remove(e)
            path.append(e)
            x = sum(E[e][:2])-x
        yield start,x,path


def _segments(M,first,last,path,L,E):
    """Flip a path between maximum-interior matchings, from the free end."""
    assert first!=last and first in L and last in L
    if path[0] in M:
        path,first = path[::-1],last
    assert path[0] not in M
    buf = []
    u = first
    for e in path:
        buf.append(e)
        u = sum(E[e][:2])-u
        if u in L:
            assert e in M
            M = M.symmetric_difference(buf)
            yield M
            buf = []
    assert not buf


def spectrum(n,edges,clique):
    E = tuple(edges)
    V,L = frozenset(range(n)),frozenset(clique)
    if n<0 or L-V or any(u not in V or v not in V or u==v or w not in (0,1)
                        for u,v,w in E):
        raise ValueError("invalid loop-free red/blue instance")
    R = V-L
    inner = {}
    color = {}
    outside = set()
    for e,(u,v,w) in enumerate(E):
        if u in L and v in L:
            if w:
                raise ValueError("red edge inside L")
            inner[min(u,v),max(u,v)] = e
        if u in R and v in R:
            outside.add(e)
            if color.setdefault(u,w)!=w or color.setdefault(v,w)!=w:
                raise ValueError("nonmonochromatic component outside L")
    if len(inner)!=len(L)*(len(L)-1)//2:
        raise ValueError("L is not a clique")

    def vertices(M):
        return {u for e in M for u in E[e][:2]}

    def fee(M):
        return sum(E[e][2] for e in M)

    @lru_cache(None)
    def optimum(U,sign):
        graph = nx.Graph()
        graph.add_nodes_from(sorted(U))
        for e,(u,v,w) in enumerate(E):
            if u in U and v in U:
                if not graph.has_edge(u,v) or graph[u][v]['weight']<sign*w:
                    graph.add_edge(u,v,weight=sign*w,e=e)
        T = nx.max_weight_matching(graph,maxcardinality=True)
        return frozenset(graph[u][v]['e'] for u,v in T)

    hi = optimum(V,1)
    if len(hi)*2!=n:
        return {}
    lo = optimum(V,-1)
    low,high = fee(lo),fee(hi)
    pair = {}
    for x in sorted(L):
        for y in sorted(L-{x}):
            M = optimum(V-{x,y},0)
            if len(M)*2==n-2:
                pair[x] = M
                break
        if x not in pair:
            raise ValueError("a clique point is never exposed")

    # Search a maximum of the other parity via the fixed-edge lemma.
    def pinned(gap):
        target = high-gap
        todo = [(V,0,frozenset(),0)]
        seen = set()
        while todo:
            U,start,F,s = todo.pop()
            key = U,start,s
            if key in seen:
                continue
            seen.add(key)
            B = optimum(U,1)
            if len(B)*2!=len(U):
                continue
            b = s+fee(B)
            if b==target:
                return F|B
            if b<target or len(F)>=2*gap:
                continue
            for e in range(start,len(E)):
                u,v,w = E[e]
                if u in U and v in U and s+w<=target:
                    todo.append((U-{u,v},e+1,F|{e},s+w))
        return None

    top = [hi]
    if (high-low)%2 and high-low==1:
        top.append(lo)
    else:
        for gap in (1,3,5):
            if high-gap<low:
                break
            found = lo if high-gap==low else pinned(gap)
            if found is not None:
                top.append(found)
                break

    result = {}
    def strip(M):
        return frozenset(e for e in M if E[e][0] in R or E[e][1] in R)

    def record(M):
        s = fee(M)
        if s not in result:
            free = sorted(L-vertices(M))
            assert not len(free)%2
            full = tuple(sorted(list(M)+[inner[x,y] for x,y in zip(free[::2],free[1::2])]))
            assert len(full)*2==n and vertices(full)==V and fee(full)==s
            result[s]=full

    H = optimum(R,0)
    def maximize(M,keep):
        # Expose pairs independently using disjoint augmenting paths in R.
        X = strip(M)
        aug = []
        for x,y,path in _parts(X&outside,H,E):
            if x!=y and path[0] in H and path[-1] in H:
                drop = {e for e in X if x in E[e][:2] or y in E[e][:2]}
                assert len(drop)==2
                aug.append(frozenset(path)|drop)
        options = {fee(X):X}
        for F in aug:
            if keep:
                for B in list(options.values()):
                    D = B^F
                    options[fee(D)] = D
            X = X^F
        if keep:
            for B in options.values():
                record(B)
        assert len(X&outside)==len(H)
        return X

    free_witness = {v:maximize(M,False) for v,M in pair.items()}

    def connect(A,B):
        # First give both matchings the same exposed clique vertices.
        record(A)
        record(B)
        for x,y,path in list(_parts(A,B,E)):
            if x!=y:
                for A in _segments(A,x,y,path,L,E):
                    record(A)
        while True:
            diff = L&vertices(A^B)
            if not diff:
                assert fee(A)==fee(B)
                return
            z = min(diff)
            for x,y,path in _parts(A,free_witness[z],E):
                if x!=y and z in (x,y):
                    break
            else:
                raise AssertionError('no path exposing selected vertex')
            for A in _segments(A,x,y,path,L,E):
                record(A)
                Q = [(i,j,F) for i,j,F in _parts(B,A,E) if i!=j]
                assert len(Q)==1
                for B in _segments(B,*Q[0],L,E):
                    record(B)
            assert (L&vertices(A^B))<diff
    bottom = maximize(lo,True)
    for M in top:
        connect(bottom,maximize(M,True))
    assert set(result)=={i for M in top for i in range(low,fee(M)+1)
                         if (i-fee(M))%2==0}
    return result
