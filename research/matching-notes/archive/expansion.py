"""Sections 58-62. Adaptive deterministic bipartite exact matching.

Always correct. Polynomial bounds require the hypotheses in the notes.
Each side has vertices 0..n-1. Edges (row,column,red_bit) keep their input IDs.
The routines can be called independently to check the intermediate certificates.
"""
from collections import deque
from exterior_red import _crossing,find
from rank_cut import distances
from residue_cut import short,short_exact,sparse
from threshold_lattice import _optimal


def cost(E,M):
    return sum(E[e][2] for e in M)


def _owner(E,X):
    return {E[e][1]:i for i,e in enumerate(X)}


def _reduced(n,E,X):
    if not n:
        return []
    owner = _owner(E,X)
    D = [(u,owner[v],w-E[X[u]][2],1) for u,v,w in E]
    p,_ = distances(n,D)
    c = [w+p[u]-p[v] for u,v,w,_ in D]
    assert min(c,default=0)>=0
    return c


def _order(n,E,c):
    # Automatic noncrossing order on forests and on unions of paths or cycles.
    adj = [set() for _ in range(2*n)]
    for (x,y,_),z in zip(E,c):
        if z==0:
            adj[x].add(n+y)
            adj[n+y].add(x)
    order,seen = [],set()
    for u in range(2*n):
        if u in seen:
            continue
        stack = [u]
        while stack:
            x = stack.pop()
            if x not in seen:
                seen.add(x)
                order.append(x)
                stack.extend(sorted(adj[x]-seen,reverse=True))
    return order


def endpoint(n,E,X,k,order=None):
    """Reduce increment k above optimum X to k charged edges.

    Return the blue crossing rank and a callable for the exact decision.
    The supplied order, if any, lists the n rows and the n columns offset by n.
    """
    c = _reduced(n,E,X)
    if order is None:
        order = _order(n,E,c)
    order = list(order)
    if sorted(order)!=list(range(2*n)):
        raise ValueError("bad endpoint order")
    F,first = [],[]
    N = 2*n
    for e,((u,v,_),z) in enumerate(zip(E,c)):
        if z>k:
            continue
        first.append((len(F),e))
        if z==0:
            F.append((u,v+n,0))
        else:
            path = [u]+list(range(N,N+2*z-2))+[v+n]
            F.extend((x,y,1-i%2) for i,(x,y) in enumerate(zip(path,path[1:])))
            N += 2*z-2
    order.extend(range(2*n,N))
    pos = {u:i for i,u in enumerate(order)}
    blue = [sorted((pos[u],pos[v])) for u,v,w in F if not w]
    rho = len(_crossing(blue)[1])
    def run():
        ans = find(N,F,k,order)
        if ans is None:
            return None
        used = set(ans)
        M = [e for f,e in first if f in used]
        return tuple(sorted(M,key=lambda e:E[e][0]))
    return rho,run


def _supply_cut(n,arcs,U,a):
    """Return S with a |S->outside U| > |S| + a^2 |S->U-S| or empty."""
    source,sink = n,n+1
    adj = [dict() for _ in range(n+2)]
    def add(x,y,value):
        adj[x][y] = adj[x].get(y,0)+value
        adj[y].setdefault(x,0)
    for x in sorted(U):
        add(x,sink,1)
    for x,y in arcs:
        if x in U and x!=y:
            if y in U:
                add(x,y,a*a)
            else:
                add(source,x,a)
    while True:
        prev = {source:None}
        Q = deque([source])
        while Q and sink not in prev:
            u = Q.popleft()
            for v,cap in adj[u].items():
                if cap and v not in prev:
                    Q.append(v)
                    prev[v] = u
        if sink not in prev:
            return set(prev)-{source}
        v,amount = sink,None
        while v!=source:
            u = prev[v]
            amount = adj[u][v] if amount is None else min(amount,adj[u][v])
            v = u
        v = sink
        while v!=source:
            u = prev[v]
            adj[u][v] -= amount
            adj[v][u] += amount
            v = u


def prune(n,arcs,blocked,a):
    U = set(range(n))-set(blocked)
    arcs = list(arcs)
    rev = [(v,u) for u,v in arcs]
    while U:
        S = _supply_cut(n,arcs,U,a) or _supply_cut(n,rev,U,a)
        if not S:
            break
        U -= S
    return U


def _cycles(E,owner,path):
    rows,stack,where = [],[],{}
    for e in path:
        u,v,_ = E[e]
        y = owner[v]
        if not rows:
            rows.append(u)
            where[u] = 0
        assert rows[-1]==u
        stack.append(e)
        if y in where:
            i = where[y]
            yield tuple(stack[i:])
            for x in rows[i+1:]:
                del where[x]
            del stack[i:]
            del rows[i+1:]
        else:
            where[y] = len(rows)
            rows.append(y)
    assert not stack


def reserve(n,E,X,blocked,R):
    """Reserve disjoint improving cycles until all short costs are generated."""
    owner = _owner(E,X)
    c = _reduced(n,E,X)
    adj = [[] for _ in range(n)]
    for e,(u,v,_) in enumerate(E):
        if X[u]!=e and c[e]<=R:
            adj[u].append((owner[v],c[e],e))
    free = set(range(n))-set(blocked)
    count = [0]*(R+1)
    generated = {0}
    def search():
        for start in sorted(free):
            queue = deque([(start,0,())])
            seen = {(start,0)}
            while queue:
                u,h,path = queue.popleft()
                if len(path)==R:
                    continue
                for v,w,e in adj[u]:
                    t = h+w
                    if v not in free or t>R or (v,t) in seen:
                        continue
                    if v==start and t not in generated:
                        for C in _cycles(E,owner,path+(e,)):
                            z = sum(c[i] for i in C)
                            if z not in generated:
                                return z,C
                        raise AssertionError("unrepresented walk decomposed into represented cycles")
                    seen.add((v,t))
                    queue.append((v,t,path+(e,)))
        return None
    items = []
    while free:
        found = search()
        if found is None:
            break
        h,C = found
        items.append((h,C))
        free.difference_update(E[e][0] for e in C)
        count[h] += 1
        if count[h]==R:
            for j in range(h,R+1):
                if j-h in generated:
                    generated.add(j)
    return items


def _chain(n,E,X):
    """Perfect matchings rounding each prefix of an alternating-cycle path."""
    if not n:
        yield ()
        return
    Y = _optimal(n,[(u,v,-w) for u,v,w in E])
    owner = _owner(E,X)
    done = set()
    ref = list(X)
    yield tuple(X)
    for start in range(n):
        u = start
        while u not in done:
            done.add(u)
            if ref[u]!=Y[u]:
                ref[u] = Y[u]
                if owner[E[Y[u]][1]]==start:
                    yield tuple(ref)
                else:
                    yield _optimal(n,[(i,j,int(ref[i]!=e))
                                      for e,(i,j,w) in enumerate(E)])
            u = owner[E[Y[u]][1]]


def _pack(items):
    table = {0:()}
    for h,C in items:
        for x in sorted(table,reverse=True):
            table.setdefault(x+h,table[x]+C)
    return table


def _bridge(n,E,X,r,initial,items,R,a,stats):
    answer = list(initial)
    owner = _owner(E,X)
    fixed = {u for u in range(n) if X[u]!=initial[u]}
    fixed.update(E[e][0] for _,C in items for e in C)
    table = _pack(items)
    delta = r-cost(E,initial)
    if delta in table:
        for e in table[delta]:
            answer[E[e][0]] = e
        stats['method'] = 'reserve'
        return tuple(answer)
    U = prune(n,[(x,owner[y]) for x,y,_ in E],fixed,a)
    stats['pruned'] = stats.get('pruned',0)+n-len(fixed)-len(U)
    if not U:
        return None
    rows = sorted(U)
    label = {x:i for i,x in enumerate(rows)}
    ids,H = [],[]
    for e,(x,y,w) in enumerate(E):
        if x in U and owner[y] in U:
            ids.append(e)
            H.append((label[x],label[owner[y]],w))
    ord_id = {e:i for i,e in enumerate(ids)}
    A = tuple(ord_id[X[x]] for x in rows)
    target = delta+cost(H,A)
    def combine(M):
        gap = target-cost(H,M)
        if gap not in table:
            return None
        for e in M:
            answer[E[ids[e]][0]] = ids[e]
        for e in table[gap]:
            answer[E[e][0]] = e
        return tuple(answer)
    chain = list(_chain(len(U),H,A))
    for M in chain:
        got = combine(M)
        if got is not None:
            stats['method'] = 'bridge'
            return got
    for M in chain:
        gap = target-cost(H,M)
        if not any(abs(gap-u)<=R for u in table):
            continue
        for T in short(len(U),H,M,len(U)+1,R).values():
            got = combine(T)
            if got is not None:
                stats['method'] = 'corrected'
                return got
    return None


def _side(n,E,X,r,R,stage,stats):
    for q in range(1,stage+1):
        M = X if q==1 else short(n,E,X,q,R).get(r%q)
        if M is None:
            continue
        fixed = {i for i in range(n) if X[i]!=M[i]}
        items = reserve(n,E,X,fixed,R)
        for a in range(1,stage+1):
            T = _bridge(n,E,X,r,M,items,R,a,stats)
            if T is not None:
                return T
    return None


def solve(n,edges,r,orders=(None,None),stats=None):
    """Return a witness or None. Unconditional polynomial time is not claimed."""
    if (not isinstance(n,int) or n<0 or not isinstance(r,int)):
        raise ValueError("bad order or target")
    E = tuple(edges)
    if any(not (0<=x<n and 0<=y<n and w in (0,1)) for x,y,w in E):
        raise ValueError("bad bipartite 0/1 graph")
    if stats is None:
        stats = {}
    stats.update(method="range",stage=0,pruned=0,radius=0)
    inv = tuple((u,v,1-w) for u,v,w in E)
    def finish(T,method):
        stats['method'] = method
        if T is not None:
            assert [E[e][0] for e in T]==list(range(n))
            assert sorted(E[e][1] for e in T)==list(range(n))
            assert cost(E,T)==r
        return T
    if not 0<=r<=n:
        return None
    X,Y = _optimal(n,E),_optimal(n,inv)
    if X is None or not cost(E,X)<=r<=cost(E,Y):
        return None
    for M in (X,Y):
        if cost(E,M)==r:
            return finish(M,'extreme')
    sides = [(E,X,r,orders[0]),(inv,Y,n-r,orders[1])]
    sides.sort(key=lambda a:a[2]-cost(a[0],a[1]))
    unit = (n+2).bit_length()
    for stage in range(1,n+1):
        R = min(n,unit*stage)
        stats.update(stage=stage,radius=R)
        for q in range(2,stage+2):
            support = sparse(n,E,q,stage)
            if support is not None and r%q not in support:
                return finish(None,'congruence')
        for H,A,z,order in sides:
            got = _side(n,H,A,z,R,stage,stats)
            if got is not None:
                return finish(got,stats["method"])
        for H,A,z,order in sides:
            k = z-cost(H,A)
            if k<=R:
                rho,run = endpoint(n,H,A,k,order)
                if rho<=R:
                    return finish(run(),'endpoint')
        if R==n:
            return finish(short_exact(n,E,X,r,R),'full')
    raise AssertionError("unreachable")
