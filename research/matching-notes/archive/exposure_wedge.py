"""Exact simultaneous two-end compression in small ancestor sets (Section 89).

No random substitution. This version expands integer polynomials exactly.
Large ranks or large ancestor sets can give exponential running time.
"""
from collections import Counter
from itertools import combinations

if __package__:
    from .exposure import Shore, _enumerate
    from .exposure_network import network, rank
else:
    from exposure import Shore, _enumerate
    from exposure_network import network, rank


def reduce_system(sources, rules):
    """Reduce one equation at a time, keeping the genuine cyclic dependencies."""
    rules = dict(rules)
    order = tuple(sorted(rules))
    for v in order:
        old = rules[v]
        rules[v] = ()
        keep = []
        for u in old:
            if rank(sources,rules,keep+[u]) > len(keep):
                keep.append(u)
        rules[v] = tuple(keep)
    free = frozenset(v for v in order if len(rules[v]) == len(sources))
    return free,{v:rules[v] for v in order if v not in free}


def _add(A,B,sign=1):
    for m,x in B.items():
        r = A.get(m,0)+x*sign
        if r:
            A[m] = r
        else:
            A.pop(m,None)
    return A


def _mul(A,B):
    C = {}
    for m,x in A.items():
        for w,y in B.items():
            key = tuple(sorted(m+w))
            C[key] = C.get(key,0)+x*y
    return {k:v for k,v in C.items() if v}


def _exterior(rows):
    # Maps column subsets to the determinant of the corresponding minor.
    layer = {0:{():1}}
    for row in rows:
        nxt = {}
        for j,p in enumerate(row):
            if not p:
                continue
            bit = 1 << j
            for used,q in layer.items():
                if used & bit:
                    continue
                sign = (-1)**bin(used >> j).count('1')
                _add(nxt.setdefault(used | bit,{}),_mul(q,p),sign)
        layer = {k:v for k,v in nxt.items() if v}
        if not layer:
            break
    return layer


def _cramer(sources, free, rules, vertex):
    """Numerators for this vertex. All coordinates have one common denominator."""
    d = len(sources)
    def initial(v,j):
        if v in free:
            return {((v,-j-1),):1}
        return {():1} if v == sources[j] else {}
    if vertex not in rules:
        return [initial(vertex,j) for j in range(d)],0
    cone = set()
    todo = [vertex]
    while todo:
        v = todo.pop()
        if v in rules and v not in cone:
            cone.add(v)
            todo.extend(rules[v])
    V = sorted(cone)
    k = len(V)
    index = {v:i for i,v in enumerate(V)}
    M = [[{} for _ in V] for v in V]
    B = [[{} for _ in range(d)] for v in V]
    for i,v in enumerate(V):
        M[i][i] = {():1}
        for u in rules[v]:
            edge = {((v,u),):1}
            if u in index:
                _add(M[i][index[u]],edge,-1)
            else:
                for j in range(d):
                    _add(B[i][j],_mul(edge,initial(u,j)))
    row = []
    for j in range(d):
        for i in range(k):
            M[i][index[vertex]] = B[i][j]
        row.append(_exterior(M).get((1<<k)-1,{}))
    return row,k


def _wedge(a,b):
    return [_add(_mul(a[i],b[j]),_mul(a[j],b[i]),-1)
            for i,j in combinations(range(len(a)),2)]


def wedge_table(shore,marked,stats=None):
    if shore.d < 2:
        return []
    if stats is None:
        stats = Counter()
    sources,rules0 = network(shore)
    free,rules = reduce_system(sources,rules0)
    stats['free rows'] += len(free)
    cache = {}
    def vec(v):
        if v not in cache:
            row,k = _cramer(sources,free,rules,v)
            stats['max cone'] = max(stats['max cone'],k)
            cache[v] = row
        return cache[v]
    out = []
    spaces = {}
    cap = shore.d*(shore.d-1)//2
    for i,(u,v,c) in enumerate(marked):
        rows = spaces.setdefault(c,[])
        if u==v or len(rows)==cap:
            continue
        w = _wedge(vec(u),vec(v))
        if _exterior(rows+[w]):
            rows.append(w)
            out.append(i)
    return out


def solve(n,free_edges,marked,stats=None):
    marked = list(marked)
    shore = Shore(n,free_edges,(x for a,b,c in marked if a!=b for x in (a,b)))
    keep = wedge_table(shore,marked,stats)
    return _enumerate(shore,marked,keep)
