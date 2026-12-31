"""Section 101. Solve bicritical inputs by covering the red endpoints.

solve(n,E,red=None) -> cost to original edge IDs. If supplied, red must
be a maximal matching in the red subgraph. Otherwise use greedy order.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
if __package__:
    from .red_chain import chain,spectrum,slabs
    from .unweighted import maximum
else:
    from red_chain import chain,spectrum,slabs
    from unweighted import maximum


def _matching(U,E,accepted):
    pos = {v:i for i,v in enumerate(sorted(U))}
    ids = [i for i in accepted if E[i][0] in U and E[i][1] in U and E[i][0]!=E[i][1]]
    result = maximum(len(U),[(pos[E[i][0]],pos[E[i][1]]) for i in ids])
    return tuple(ids[j] for j in result)


def _cover(U,E,ids,C):
    C = tuple(sorted(U&C))
    owner = {i:min(set(E[i][:2])&set(C)) for i in ids if E[i][2]}
    result = {}
    for size in range(len(C)+1):
        for group in combinations(C,size):
            paid = frozenset(group)
            use = [i for i in ids if paid.intersection(E[i][:2])==
                   (frozenset([owner[i]]) if i in owner else frozenset())]
            M = _matching(U,E,use)
            if 2*len(M)==len(U):
                result[size] = M
                break
    return result


def _pieces(n,E,F,P,M):
    """Split F into marks on PM components and one group per augmenting path."""
    by_edge = [[] for _ in range(n)]
    for i in set(M)^set(P):
        for v in E[i][:2]:
            by_edge[v].append(i)
    seen = set()
    rest = set(F)
    for x in range(n):
        if len(by_edge[x])!=1 or x in seen:
            continue
        v = x
        path = set()
        while v not in seen:
            seen.add(v)
            choices = [i for i in by_edge[v] if i not in path]
            if not choices:
                break
            e = choices[0]
            path.add(e)
            u,w,_ = E[e]
            v = w if u==v else u
        marks = F & path
        assert marks
        rest.difference_update(marks)
        yield tuple(sorted(set(P)^path)),marks
    yield None,rest


def solve(n,edges,red=None,stats=None,check=True):
    """Compute spectra on bicritical graphs (n>=4). Loops are ignored."""
    if stats is None:
        stats = Counter()
    E = tuple(edges)
    V = frozenset(range(n))
    ids = tuple(i for i,(u,v,c) in enumerate(E) if u!=v)
    if n<4 or n%2 or any(c not in (0,1) or u not in V or v not in V for u,v,c in E):
        raise ValueError("expected a red-blue graph of even order n>=4")
    P = _matching(V,E,ids)
    if 2*len(P)!=n or check and any(len(_matching(V-{x,y},E,ids))*2!=n-2
                                    for x,y in combinations(V,2)):
        raise ValueError("graph is not bicritical")
    if red is None:
        red,used = [],set()
        for i in ids:
            u,v,c = E[i]
            if c and used.isdisjoint((u,v)):
                red.append(i)
                used.update((u,v))
    F = frozenset(red)
    C = frozenset(v for i in F for v in E[i][:2])
    if (len(C)!=2*len(F) or any(E[i][2]!=1 for i in F) or
            any(E[i][2] and C.isdisjoint(E[i][:2]) for i in ids)):
        raise ValueError("expected a maximal red matching")
    M = tuple(F)+_matching(V-C,E,ids)
    plans = []
    stats['holes'] = n-2*len(M)
    stats['red matching'] = len(F)
    bound = 0
    for N,marks in _pieces(n,E,F,P,M):
        if N is None:
            bound += 2*len(marks)
            continue
        marked = [(u,v,int(i in marks)) for i,(u,v,c) in enumerate(E)]
        k,cuts = chain(n,marked,N)
        pts = frozenset(v for i in marks for v in E[i][:2])
        assert all(len(U&pts)<=8*k+2 for arcs in slabs(n,cuts) for S,T,U in arcs)
        if cuts:
            plans.append(cuts)
        bound += min(len(pts),8*k+2)
        stats['sum retained'] += k
        stats['cuts'] += len(cuts)
    stats['cover bound'] = bound
    stats['active chains'] = len(plans)

    @lru_cache(None)
    def recurse(j,U):
        if not U:
            return {0:()}
        if len(U)%2:
            return {}
        stats['queries'] += 1
        if j==len(plans):
            stats['max cover'] = max(stats['max cover'],len(C&U))
            assert len(C&U)<=bound
            J = [i for i in ids if E[i][0] in U and E[i][1] in U]
            return _cover(U,E,J,C)
        return spectrum(n,plans[j],lambda B:recurse(j+1,B),within=U)

    out = recurse(0,V)
    for c,M in out.items():
        assert sorted(v for e in M for v in E[e][:2])==list(range(n))
        assert sum(E[e][2] for e in M)==c
    return out
