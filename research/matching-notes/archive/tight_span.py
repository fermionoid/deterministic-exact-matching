"""Section 47. Tight-cut decomposition, then Section 46 at each local query.

The active vertex of a contraction is represented by its original vertex set.
The spectrum includes a concrete witness in original edge IDs for each cost.
"""
from collections import Counter,deque
from itertools import combinations

from general_span import _perfect,prepare,spectrum as local_spectrum


def _cut(n,edges,M,witnesses):
    """A nontrivial odd cut crossed once by every current witness, if any."""
    if n<6:
        return None
    count = Counter(e for W in witnesses for e in W)
    demand = len(witnesses)
    pairs = [edges[e] for e in M]
    for i,(s,t) in enumerate(pairs):
        # Orienting the distinguished edge fixes the global complement.
        # Two ordered additional pairs force both sides to be nontrivial.
        for j in range(len(pairs)):
            if j==i:
                continue
            for k in range(len(pairs)):
                if k==i or k==j:
                    continue
                rep = {s:0,t:1}
                for l,(x,y) in enumerate(pairs):
                    if l!=i:
                        rep[x]=rep[y]=0 if l==j else 1 if l==k else l+2
                residual = [Counter() for _ in range(len(pairs)+2)]
                for e,c in count.items():
                    x,y = (rep[v] for v in edges[e])
                    if x!=y:
                        residual[x][y] += c
                        residual[y][x] += c
                val = 0
                while val<=demand:
                    prev = {0:None}
                    todo = deque([0])
                    while todo and 1 not in prev:
                        u = todo.popleft()
                        for v,c in residual[u].items():
                            if c>0 and v not in prev:
                                prev[v]=u
                                todo.append(v)
                    if 1 not in prev:
                        assert val==demand
                        return frozenset(v for v in range(n) if rep[v] in prev)
                    amount = demand+1
                    v = 1
                    while v:
                        u = prev[v]
                        amount = min(amount,residual[u][v])
                        v = u
                    val += amount
                    v = 1
                    while v:
                        u = prev[v]
                        residual[u][v] -= amount
                        residual[v][u] += amount
                        v = u
    return None


def _tight(n,E):
    V = frozenset(range(n))
    G = [(x,y,e) for e,(x,y) in enumerate(E)]
    M = _perfect(V,G)
    assert M is not None
    witnesses = [M]
    while True:
        S = _cut(n,E,M,witnesses)
        if S is None:
            return None
        cross = [e for x,y,e in G if (x in S)!=(y in S)]
        for e,f in combinations(cross,2):
            D = set(E[e]+E[f])
            if len(D)<4:
                continue
            W = _perfect(V-D,G)
            if W is not None:
                witnesses.append(W+(e,f))
                break
        else:
            return S


def _family(V,pairs):
    """Reduce all parts by tight cuts. The orientation avoids vertex 0."""
    result = set()
    todo = [[frozenset([v]) for v in sorted(V)]]
    while todo:
        parts = todo.pop()
        if len(parts)<6:
            continue
        owner = {v:i for i,S in enumerate(parts) for v in S}
        E = sorted({tuple(sorted((owner[u],owner[v]))) for u,v in pairs
                    if owner[u]!=owner[v]})
        I = _tight(len(parts),E)
        if I is None:
            continue
        A = [S for i,S in enumerate(parts) if i in I]
        B = [S for i,S in enumerate(parts) if i not in I]
        X = frozenset().union(*A)
        Y = V-X
        result.add(Y if 0 in X else X)
        todo.append(A+[Y])
        todo.append(B+[X])
    return result


def spectrum(n,edges,stats=None):
    """Compute all matching costs. With stats, report local cover parameters."""
    E = tuple(edges)
    if stats is None:
        stats = {}
    stats.update(cuts=0,queries=0,max_local=0,global_span=0)
    prep = prepare(n,E)
    if prep is None:
        return {}
    A,a,g,C,h = prep
    if not g:
        return {a//2:A}
    stats['global_span'] = sum(h)
    V = frozenset(range(n))
    family = _family(V,{E[e][:2] for e in C})
    stats['cuts'] = len(family)
    table = {}
    for S in sorted(family|{V},key=lambda A:(len(A),sorted(A))):
        proper = [T for T in family if T<S]
        child = [T for T in proper if not any(T<U for U in proper)]
        free = S-frozenset().union(*child)
        parts = child+[frozenset([v]) for v in sorted(free)]
        col = {v:j for j,X in enumerate(parts) for v in X}
        m = len(parts)
        # Each variant carries the original edge plus any child completions.
        inside,cross = [],{}
        for e in C:
            u,v,w = E[e]
            i,j = col.get(u,m),col.get(v,m)
            if i==j:
                continue
            options = [(w,(e,))]
            for k in (i,j):
                if k<len(child):
                    F = table[child[k],e]
                    options = [(b+c,T+U) for b,T in options for c,U in F.items()]
            dest = inside if m not in (i,j) else cross.setdefault(e,[])
            dest.extend((i,j,c,M) for c,M in options)
        for port in ([None] if S==V else sorted(cross)):
            choices = inside if port is None else inside+cross[port]
            graph = [(i,j,c) for i,j,c,M in choices]
            size = m+int(port is not None)
            stats['queries'] += 1
            check = prepare(size,graph)
            assert check is not None
            stats['max_local'] = max(stats['max_local'],sum(check[4]))
            result = {}
            for cost,found in local_spectrum(size,graph).items():
                W = tuple(e for i in found for e in choices[i][3] if e!=port)
                value = cost-(0 if port is None else E[port][2])
                assert sum(E[e][2] for e in W)==value
                result[value] = tuple(sorted(W))
            table[S,port] = result
    assert stats['max_local']<=stats['global_span']
    return table[V,None]
