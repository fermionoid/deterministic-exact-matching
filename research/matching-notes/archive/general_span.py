"""Sections 46 and 50. Exact general matching by double-cover span and layers.

No external dependencies. An input edge is (u,v,integer_cost). The vertices
are 0..n-1. Ignore loops and preserve parallel edges and original IDs. The
spectrum is exact, with potentially exponential time in the cover parameter.
"""
from collections import deque
from itertools import combinations, product

from span_layers import normalize, _boxes
from rank_cut import distances, matching
from threshold_lattice import _optimal


def _perfect(vertices, edge_list):
    """Ordinary unweighted matching, using an alternating forest with blossoms.

    Return edge IDs, not endpoints. Parallel edges can use one representative.
    """
    if len(vertices)%2:
        return None
    index = {v:i for i,v in enumerate(sorted(vertices))}
    n = len(vertices)
    adj = [dict() for _ in range(n)]
    for u,v,e in edge_list:
        if u==v or u not in index or v not in index:
            continue
        x,y = index[u],index[v]
        adj[x][y]=adj[y][x]=e
    mate = [-1]*n

    def augment(root):
        parent = [-1]*n
        base = list(range(n))
        outer = {root}
        todo = deque([root])

        def ancestors(u):
            while True:
                v = base[u]
                yield v
                if v==root:
                    break
                u = parent[mate[v]]

        def shrink(u,v):
            seen = set(ancestors(u))
            common = next(x for x in ancestors(v) if x in seen)
            merged = set()
            for a,b in ((u,v),(v,u)):
                while base[a]!=common:
                    y = mate[a]
                    merged.update((base[a],base[y]))
                    parent[a] = b
                    a,b = parent[y],y
            for x in range(n):
                if base[x] in merged:
                    base[x] = common
                    if x not in outer:
                        outer.add(x)
                        todo.append(x)

        while todo:
            u = todo.popleft()
            for v in adj[u]:
                if base[u]==base[v] or mate[u]==v:
                    continue
                if v in outer:
                    shrink(u,v)
                elif parent[v]<0:
                    parent[v] = u
                    if mate[v]<0:
                        x = v
                        while x>=0:
                            y = parent[x]
                            mate[x],mate[y],x = y,x,mate[y]
                        return True
                    outer.add(mate[v])
                    todo.append(mate[v])
        return False

    for u in range(n):
        if mate[u]<0 and not augment(u):
            return None
    return tuple(adj[i][v] for i,v in enumerate(mate) if i<v)


def prepare(n,edges):
    """Prune unusable edges and extract the signed integral upper potentials.

    Return None if infeasible, otherwise (baseline_witness, a, g, C, h).
    The constant case uses g=0 and empty C,h. In the other cases,
    2*w(M)=a+g*sum(C[e] for e in M), C[uv]<=h[u]+h[v].
    """
    E = tuple(edges)
    if not isinstance(n,int) or n<0 or any(
        not (isinstance(i,int) and isinstance(j,int) and isinstance(w,int)
             and 0<=i<n and 0<=j<n) for i,j,w in E):
        raise ValueError('bad graph')
    V = set(range(n))
    G = [(u,v,e) for e,(u,v,w) in enumerate(E) if u!=v]
    A = _perfect(V,G)
    if A is None:
        return None
    ok = {}
    good = []
    cover = []
    for u,v,e in G:
        key = min(u,v),max(u,v)
        if key not in ok:
            ok[key] = _perfect(V-{u,v},G) is not None
        if ok[key]:
            good.append(e)
            cover.extend(((u,v,E[e][2]),(v,u,E[e][2])))
    B,a,g,c,p,q = normalize(n,tuple(cover))
    if not g:
        assert a==2*sum(E[e][2] for e in A)
        return A,a,g,{},[]
    h = [p[i]-q[i] for i in range(n)]
    C = {e:c[2*i]+c[2*i+1] for i,e in enumerate(good)}
    assert all(0<=C[e]<=h[E[e][0]]+h[E[e][1]] for e in good)
    return A,a,g,C,h


def layer_score(h,reset_width=2):
    """Largest sum of squared widths between resets, peak, total squares."""
    events = {}
    for z in h:
        if z:
            events[abs(z)] = events.get(abs(z),0)+(1 if z>0 else -1)
    levels = sorted(events,reverse=True)+[0]
    d = run = longest = peak = squares = 0
    for t,u in zip(levels,levels[1:]):
        d += events[t]
        assert d>=0
        peak = max(peak,d)
        cost = (t-u)*d*d
        squares += cost
        run = run+cost if d>reset_width else 0
        longest = max(longest,run)
    return longest,peak,squares


def spread_heights(E,C,h,reset_width=2):
    """Try shortest-path duals of both orientations in bipartite components.

    The layer score can only improve. No claim of globally minimum width.
    """
    h = list(h)
    score = layer_score(h,reset_width)
    adj = [set() for _ in h]
    for e in C:
        u,v,_ = E[e]
        adj[u].add(v)
        adj[v].add(u)
    side = {}
    for start in range(len(h)):
        if start in side:
            continue
        side[start] = 0
        order = [start]
        bip = True
        for u in order:
            for v in sorted(adj[u]):
                if v not in side:
                    side[v] = 1-side[u]
                    order.append(v)
                elif side[v]==side[u]:
                    bip = False
        if not bip:
            continue
        L = {u:i for i,u in enumerate(v for v in order if not side[v])}
        R = {u:i for i,u in enumerate(v for v in order if side[v])}
        k = len(R)
        assert k==len(L)
        F = []
        for e in C:
            u,v,_ = E[e]
            if v in L:
                u,v = v,u
            if u in L:
                F.append((L[u],R[v],-C[e]))
        B = _optimal(k,F)
        arcs = [(F[B[i]][1],j,w-F[B[i]][2],1) for i,j,w in F]
        for sign in (1,-1):
            graph = arcs if sign==1 else [(v,u,w,1) for u,v,w,_ in arcs]
            for root in range(k):
                D,_ = distances(k,graph,root)
                q = [sign*d for d in D]
                base = min(q)
                q = [z-base for z in q]
                p = [q[F[e][1]]-F[e][2] for e in B]
                candidate = list(h)
                for u,i in L.items():
                    candidate[u] = p[i]
                for u,j in R.items():
                    candidate[u] = -q[j]
                assert sum(candidate)==sum(h) and max(map(abs,candidate))<=sum(h)
                assert all(candidate[E[e][0]]+candidate[E[e][1]]>=C[e] for e in C)
                new_score = layer_score(candidate,reset_width)
                if new_score<score:
                    h,score = candidate,new_score
    return h


def _recover(E,steps,final):
    chosen = set(final)
    for rows,cols,inside,owner in reversed(steps):
        exposed = [owner[x] for e in chosen for x in E[e][:2] if x in owner]
        assert len(set(exposed))==len(exposed)==len(rows)-len(cols)
        M = matching(rows-set(exposed),cols,inside)
        assert M is not None
        chosen.update(M)
    return tuple(sorted(chosen))


def _finish(E,C,h,groups,paid):
    zero = {v for v,z in enumerate(h) if not z}
    vertices = zero|set(groups.values())
    G = []
    for e,c in C.items():
        u,v,_ = E[e]
        if (u in zero or u in groups) and (v in zero or v in groups):
            if paid.get(u,0)+paid.get(v,0)==c:
                a,b = groups.get(u,u),groups.get(v,v)
                if a!=b:
                    G.append((a,b,e))
    return _perfect(vertices,G)


def spectrum(n,edges,reset_width=2,stats=None,spread=True):
    """All attainable costs and a witness per cost.

    On levels with at most reset_width remaining rows, commit to an
    unordered set of exposed original vertices and merge equivalent states.
    A fixed nonnegative reset_width preserves the parameter bound.
    Use reset_width=-1, spread=False to run Section 46 without either change.
    """
    E = tuple(edges)
    if stats is not None:
        stats.update(popped=0,merged=0,max_width=0,span=0,block=0)
    prep = prepare(n,E)
    if prep is None:
        return {}
    A,a,g,C,h = prep
    if not g:
        return {a//2:A}
    if spread and layer_score(h,reset_width)[1]>1:
        h = spread_heights(E,C,h,reset_width)
    if stats is not None:
        stats['span'] = sum(h)
        stats['block'],stats['max_width'],_ = layer_score(h,reset_width)
    answer = {}
    seen = set()
    # State carries a map from original positive endpoints to proxy rows.
    # paid[u] counts the 1s on the route followed by this particular vertex.
    stack = [(max(h),{}, {},0,())]
    while stack:
        t,groups,paid,total,steps = stack.pop()
        if stats is not None:
            stats['popped'] += 1
        if not t:
            final = _finish(E,C,h,groups,paid)
            if final is None:
                continue
            assert (a+g*total)%2==0
            w = (a+g*total)//2
            if w not in answer:
                M = _recover(E,steps,final)
                assert len(M)*2==n and {x for e in M for x in E[e][:2]}==set(range(n))
                assert sum(E[e][2] for e in M)==w
                answer[w] = M
            continue
        owner = dict(groups)
        owner.update((v,v) for v,z in enumerate(h) if z==t)
        rows = set(owner.values())
        cols = {v for v,z in enumerate(h) if z==-t}
        inside = []
        for e,c in C.items():
            u,v,_ = E[e]
            if u in cols:
                u,v = v,u
            if v in cols and u in owner and paid.get(u,0)==c:
                inside.append((owner[u],v,e))
        M = matching(rows,cols,inside)
        if M is None:
            continue
        d = len(rows)-len(cols)
        step = steps+((rows,cols,inside,owner),)
        if d<=reset_width:
            for T in combinations(sorted(owner),d):
                exposed = {owner[v] for v in T}
                if len(exposed)!=d or matching(rows-exposed,cols,inside) is None:
                    continue
                new = {v:n+i for i,v in enumerate(T)}
                for bits in product((0,1),repeat=d):
                    amounts = {v:paid.get(v,0)+bit for v,bit in zip(T,bits)}
                    value = total+sum(bits)
                    key = t-1,tuple(amounts.items()),value
                    if key in seen:
                        if stats is not None:
                            stats['merged'] += 1
                        continue
                    seen.add(key)
                    stack.append((t-1,new,amounts,value,step))
            continue
        for parts in _boxes(rows,cols,inside,M,d):
            rank = {v:j for j,B in enumerate(parts) for v in B}
            new = {v:n+rank[i] for v,i in owner.items() if i in rank}
            for bits in product((0,1),repeat=d):
                amounts = {v:paid.get(v,0)+bits[j-n] for v,j in new.items()}
                stack.append((t-1,new,amounts,total+sum(bits),step))
    return answer
