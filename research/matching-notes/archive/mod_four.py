"""Section 39. Bipartite matching with a specified residue modulo four.

Vertices on each shore are numbered 0..n-1. Edges are (left,right,weight),
possibly parallel. The returned witness is a tuple of original edge indices.
The worst-case polynomial bound proved in the notes is astronomical. On
practical instances the structural search may amount to exhaustive search.

The optional spectrum() also works over integers. Its running time depends
on the size of the deleted set and the numeric range. There is no uniform
polynomial guarantee in that mode. None means a supplied limit was too low.
"""
from itertools import combinations

from one_hit import Result
from parity_hull import _opt
from threshold_lattice import _optimal


def _limit(n):
    """Evaluate min(n,K) from 39.11-12, capping monotone operations."""
    if n <= 1 << 1024:
        return n

    def R(j, t):
        if t >= n:
            return n
        if j == 1:
            return min(n, ((t-1) << 1024)+1)
        s = R(j-1, t)+1
        # Greedily select s vertices and keep only one color of possible
        # completions for each (j-1)-set, then use a (j-1)-uniform coloring.
        exponent = 1024 * s**j
        return n if exponent >= n.bit_length() else min(n, s << exponent)

    def iterate(t):
        for _ in range(20):
            t = min(n, 100*t)
            for j in range(1,5):
                t = R(j, t)
            if t == n:
                break
        return t

    b = iterate(100)
    c = iterate(b)
    B = min(n, (b+2)**200)
    D = min(n, (c+2)**200 * (B+1))
    M = 2*D+1
    return min(n, 48*M+192*M*M)


def _validate(n, edges):
    if (not isinstance(n, int) or n < 0 or any(
        not (isinstance(i,int) and isinstance(j,int) and
             0 <= i < n and 0 <= j < n and isinstance(w,int))
        for i,j,w in edges)):
        raise ValueError("invalid bipartite graph")


def _blocks(n, arcs, deleted, mod):
    """Return a topological SCC order, or None on an inconsistent arc."""
    # Transitive closure by searches also handles isolated vertices.
    V = set(range(n)) - deleted
    adj = [[] for i in range(n)]
    for i,j,w in arcs:
        if i in V and j in V:
            adj[i].append((j,w))
    reach = {}
    for i in V:
        todo = [i]
        reach[i] = {i}
        for v in todo:
            for u,_ in adj[v]:
                if u not in reach[i]:
                    todo.append(u)
                    reach[i].add(u)
    result = []
    # Strictly more reachable vertices before any proper successor.
    while V:
        v = max(V, key=lambda t: (len(reach[t]), -t))
        group = frozenset(u for u in reach[v] if v in reach[u])
        potential, queue = {v:0}, [v]
        for i in queue:
            for j,w in adj[i]:
                if j not in group:
                    continue
                a = potential[i]+w
                if mod:
                    a %= mod
                if j not in potential:
                    potential[j] = a
                    queue.append(j)
                elif potential[j] != a:
                    return None
        result.append(group)
        V -= group
    return result


def _external(E, Z):
    """Enumerate precisely the matching edges incident with deleted pairs."""
    adj = {}
    for e,(i,j,_) in enumerate(E):
        adj.setdefault((0,i),[]).append(e)
        adj.setdefault((1,j),[]).append(e)
    stack = [(set(),set(),())]
    while stack:
        left, right, chosen = stack.pop()
        if Z-left:
            v = (0,min(Z-left))
        elif Z-right:
            v = (1,min(Z-right))
        else:
            yield left, right, chosen
            continue
        for e in adj.get(v, ()):
            i,j,_ = E[e]
            if i not in left and j not in right:
                stack.append((left | {i},right | {j},chosen+(e,)))


def _inside(E, internal, rows, cols):
    if len(rows) != len(cols):
        return None
    if not rows:
        return ()
    L = {v:i for i,v in enumerate(sorted(rows))}
    R = {v:i for i,v in enumerate(sorted(cols))}
    usable = [e for e in internal if E[e][0] in rows and E[e][1] in cols]
    M = _optimal(len(rows), [(L[E[e][0]],R[E[e][1]],0) for e in usable])
    return None if M is None else tuple(usable[k] for k in M)


def _table(n, E, Z, blocks, mod):
    slot = {u:i for i,B in enumerate(blocks) for u in B}
    inside = [[] for B in blocks]
    out = [[] for B in blocks]
    for e,(i,j,_) in enumerate(E):
        if i in Z or j in Z:
            continue
        assert slot[i] <= slot[j]
        (inside if slot[i] == slot[j] else out)[slot[i]].append(e)

    def cost(M):
        w = sum(E[e][2] for e in M)
        return w % mod if mod else w

    result = {}
    for L,R,F in _external(E,Z):
        table = {(frozenset(),cost(F)):F}
        for k,B in enumerate(blocks):
            nxt = {}
            left = B-L
            for (front,_),M in table.items():
                remaining = front-B
                right = B-R-front
                count = len(left)-len(right)
                if count < 0 or count + len(remaining) > len(Z):
                    continue
                candidates = [e for e in out[k] if E[e][0] in left
                              and E[e][1] not in R and E[e][1] not in front]
                for T in combinations(candidates, count):
                    X = {E[e][0] for e in T}
                    Y = {E[e][1] for e in T}
                    if len(X)!=count or len(Y)!=count:
                        continue
                    inner = _inside(E,inside[k],left-X,right)
                    if inner is not None:
                        full = M+T+inner
                        nxt.setdefault((remaining | Y,cost(full)), full)
            table = nxt
            if not table:
                break
        for (front,w),M in table.items():
            assert not front and len(M)==n
            result.setdefault(w,tuple(sorted(M,key=lambda e:E[e][0])))
    return result


def spectrum(n, edges, mod=4, limit=None, base=None):
    """Compute possible residues, or actual weights if mod is None.

    Empty dict means no perfect matching. None means no small enough set Z.
    A supplied base must be in left vertex order.
    """
    edges = tuple(edges)
    _validate(n,edges)
    if mod is not None and (not isinstance(mod,int) or mod<1):
        raise ValueError("mod must be positive or None")
    if limit is None:
        limit = n
    if limit<0:
        raise ValueError("negative deletion limit")
    if base is None:
        base = _optimal(n, [(i,j,0) for i,j,_ in edges])
        if base is None:
            return {}
    if (len(base)!=n or any(not 0<=e<len(edges) or edges[e][0]!=i
                            for i,e in enumerate(base))
        or len({edges[e][1] for e in base})!=n):
        raise ValueError("invalid base matching")
    idx = {edges[e][1]:i for i,e in enumerate(base)}
    E = tuple((i,idx[j],w%mod if mod else w) for i,j,w in edges)
    arcs = [(i,j,w-E[base[i]][2]) for i,j,w in E]
    for size in range(min(limit,n)+1):
        for deleted in combinations(range(n),size):
            Z = frozenset(deleted)
            blocks = _blocks(n,arcs,Z,mod)
            if blocks is not None:
                return _table(n,E,Z,blocks,mod)
    return None


def _decision(n, E, r):
    base = _opt(n,E,r%2,[0]*len(E))
    if base is None:
        return False, None
    if sum(E[e][2] for e in base)%4==r:
        return True,base
    table = spectrum(n,E,4,_limit(n),base)
    if table is None:
        # This branch uses the no-instance theorem of section 39.
        return True,None
    return r in table, table.get(r)


def solve(n, edges, target):
    """Decide congruence modulo 4, not equality to target."""
    edges = tuple(edges)
    _validate(n,edges)
    E = tuple((i,j,w%4) for i,j,w in edges)
    r = target%4
    ok,M = _decision(n,E,r)
    if not ok:
        return Result("NO",reason="residue absent")
    if M is None:
        chosen = list(range(len(E)))
        for e in range(len(E)):
            trial = [j for j in chosen if j!=e]
            if _decision(n,tuple(E[j] for j in trial),r)[0]:
                chosen = trial
        M = tuple(sorted(chosen,key=lambda e:E[e][0]))
    assert (len(M)==n and {E[e][0] for e in M}==set(range(n))
            and {E[e][1] for e in M}==set(range(n))
            and sum(E[e][2] for e in M)%4==r)
    return Result("YES",M,reason="residue witness")
