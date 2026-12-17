"""Hidden-face search for exact matching. See unknown_faces.md for guarantees.

Input edges are (u,v,red_bit), vertices 0..n-1. Parallel edge IDs are
preserved, loops ignored. Needs networkx for exact integer-weight matching.
bounded returns ("YES", tuple of edge IDs), ("NO", None) or ("UNKNOWN", None).
solve increases the depth, then uses an exhaustive fallback when necessary.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm

import networkx as nx


def _scalar(values, matching):
    return sum(values[i] for i in matching)


def _optimal(n, edges, costs):
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    for i, (u, v, _) in enumerate(edges):
        if not graph.has_edge(u, v) or costs[i] < graph[u][v]['cost']:
            graph.add_edge(u, v, cost=costs[i], weight=-costs[i], idx=i)
    pairs = nx.max_weight_matching(graph, maxcardinality=True, weight="weight")
    if len(pairs)*2 != n:
        return None
    return tuple(sorted(graph[u][v]['idx'] for u, v in pairs))


def _rref_witnesses(m, opt, first):
    # Reduced incidence rows. The associated transformation rows express
    # each reduced row in terms of the list of real matching witnesses.
    rows = {}
    basis = []

    def extend(M):
        v = [Fraction(int(i in M)) for i in range(m)]
        c = [Fraction(0)]*len(basis)+[Fraction(1)]
        for j, (r, t) in rows.items():
            if v[j]:
                a = v[j]
                v = [x-a*y for x,y in zip(v, r)]
                for i, x in enumerate(t):
                    c[i] -= a*x
        j = next(i for i in range(m) if v[i])
        a = v[j]
        v = [x/a for x in v]
        c = [x/a for x in c]
        for k, (r, t) in list(rows.items()):
            a = r[j]
            rows[k] = ([x-a*y for x,y in zip(r, v)],
                       [x-a*y for x,y in zip(t+[Fraction(0)], c)])
        rows[j] = (v,c)
        basis.append(M)

    extend(first)
    while True:
        for free in range(m):
            if free in rows:
                continue
            x = [Fraction(0)]*m
            x[free] = Fraction(1)
            for pivot, (row, _) in rows.items():
                x[pivot] = -row[free]
            den = lcm(*(a.denominator for a in x))
            d = tuple(int(a*den) for a in x)
            M = opt(d)
            if _scalar(d,M) == 0:
                M = opt(tuple(-a for a in d))
            if _scalar(d,M) != 0:
                extend(M)
                break
        else:
            return basis, rows


def _floor(n, edges, target, opt, first, stats):
    """Strict strip test on an arbitrary face. Uses an integrality oracle."""
    from face_integral import integral
    m = len(edges)
    red = tuple(e[2] for e in edges)
    basis, rows = _rref_witnesses(m, opt, first)
    diff = [_scalar(red, M)-target for M in basis]
    if 0 in diff:
        return "YES", basis[diff.index(0)]
    # Only the vector of floor values on the basis determines the candidate.
    cache = {}
    for q in range(2, n+1):
        for p in range(1, q):
            if gcd(p,q) != 1 or any((p*z) % q == 0 for z in diff):
                continue
            rhs = tuple((p*z)//q for z in diff)
            if rhs not in cache:
                f = [Fraction(0)]*m
                for pivot, (_, transform) in rows.items():
                    f[pivot] = sum(t*x for t,x in zip(transform, rhs))
                den = lcm(*(a.denominator for a in f))
                cache[rhs] = (tuple(f), den, None)
            f, den, good = cache[rhs]
            if good is False:
                continue
            d = tuple(den*p*x-q*int(den*b) for x,b in zip(red,f))
            lo = opt(d)
            if _scalar(red,lo) == target:
                return "YES",lo
            if _scalar(d,lo) <= den*p*target:
                continue
            hi = opt(tuple(-x for x in d))
            if _scalar(red,hi) == target:
                return "YES",hi
            if _scalar(d,hi) >= den*(p*target+q):
                continue
            if good is None:
                good = (den == 1 or integral(n,edges,opt,f))
                cache[rhs] = (f,den,good)
            if good:
                stats["strips"] += 1
                return "NO",None
    return "UNKNOWN",None


def _test_leaf(n, edges, r, opt, tail, stats):
    m = len(edges)
    red = tuple(e[2] for e in edges)
    low, high = set(), set()
    first = None
    for size in range(min(m, n//2, 2*tail)+1):
        for pin in combinations(range(m),size):
            if len({v for i in pin for v in edges[i][:2]}) < 2*size:
                continue
            for sign in (1,-1):
                weights = tuple(sign*x - (n+1)*int(i in pin) for i,x in enumerate(red))
                M = opt(weights)
                if not all(i in M for i in pin):
                    break
                if first is None:
                    first = M
                val = _scalar(red,M)
                if val == r:
                    return "YES",M
                (low if val < r else high).add(val)
    if len(low) <= tail or len(high) <= tail:
        return "NO",None
    return _floor(n,edges,r,opt,first,stats)


def _degree_two(n, edges, r, opt):
    """If the support is a union of paths and cycles, compute its spectrum."""
    remaining = set(range(len(edges)))
    adj = [[] for _ in range(n)]
    while remaining:
        M = opt(tuple(-int(i in remaining) for i in range(len(edges))))
        new = remaining.intersection(M)
        if not new:
            break
        for e in new:
            for v in edges[e][:2]:
                adj[v].append(e)
                if len(adj[v]) > 2:
                    return "UNKNOWN",None
        remaining.difference_update(new)
    # A degree-one endpoint forces its neighbor to have degree one on the
    # support. Each remaining even cycle has exactly two alternating choices.
    seen = set()
    table = {0: ()}
    for root in range(n):
        if root in seen:
            continue
        v, prev, walk = root, -1, []
        while v not in seen:
            seen.add(v)
            e = next((j for j in adj[v] if j != prev),None)
            if e is None:
                break
            walk.append(e)
            a,b,_ = edges[e]
            v,prev = a^b^v,e
        assert len(walk)==1 or (walk and len(walk)%2==0 and v==root)
        options = [tuple(walk[::2])]
        if len(walk)>1:
            options.append(tuple(walk[1::2]))
        out = {}
        for add in options:
            value = sum(edges[e][2] for e in add)
            for s, used in table.items():
                if s+value <= r:
                    out.setdefault(s+value, used+add)
        table = out
    if r in table:
        return "YES",tuple(sorted(table[r]))
    return "NO",None


def _normalize(cost, val):
    # All matchings have n/2 edges. Remove common factors only.
    a = gcd(val, *cost)
    return (tuple(x//a for x in cost),val//a) if a else (tuple(cost),val)


def bounded(n, edges, target, depth=1, tail=0, *, stats=None):
    if min(n,depth,tail) < 0:
        raise ValueError("negative parameter")
    given = tuple(edges)
    if any(min(u,v)<0 or max(u,v)>=n or w not in (0,1) for u,v,w in given):
        raise ValueError("invalid edge")
    if n%2 or not 0 <= target <= n//2:
        return "NO",None
    if n == 0:
        return "YES",()
    original = [i for i,(u,v,_) in enumerate(given) if u != v]
    edges = tuple(given[i] for i in original)
    m = len(edges)
    if stats is None:
        stats = {}
    stats.update(nodes=0, shrinks=0, strips=0, optimizations=0, degree_two=0)
    zero = (0,)*m
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from((u,v) for u,v,_ in edges)
    bip = nx.is_bipartite(graph)

    @lru_cache(None)
    def ordinary(cost):
        stats["optimizations"] += 1
        return _optimal(n,edges,cost)

    @lru_cache(None)
    def visit(face, rhs, k):
        stats["nodes"] += 1
        base = ordinary(face)
        if base is None or _scalar(face,base) != rhs:
            return "NO",None

        def opt(weights):
            scale = 2*sum(abs(v) for v in weights)+1
            return ordinary(tuple(scale*y+x for y,x in zip(face,weights)))

        answer = _test_leaf(n,edges,target,opt,tail,stats)
        if answer[0] == "UNKNOWN":
            answer = _degree_two(n,edges,target,opt)
            if answer[0] != "UNKNOWN":
                stats["degree_two"] += 1
        if answer[0] != "UNKNOWN" or k==0:
            return answer
        single, double = set(), set()
        endpoint = [set(e[:2]) for e in edges]
        # On a bipartite graph all faces are specified by zeros alone.
        for size in range(1, 2 if bip else 3):
            for pin in combinations(range(m),size):
                if size==2:
                    i,j = pin
                    if i in single or j in single or endpoint[i] & endpoint[j]:
                        double.add((i,j))
                        continue
                f = tuple((size+1)*x-int(i in pin) for i,x in enumerate(face))
                value = (size+1)*rhs-size
                sub = visit(*_normalize(f,value),k-1)
                if sub[0]=="YES":
                    return sub
                if sub[0]=="NO":
                    if size==1:
                        single.add(pin[0])
                    else:
                        double.add(pin)
        stats["shrinks"] += 1
        if bip:
            add = tuple(int(i in single) for i in range(m))
            need = 0
        else:
            from face_cover import shrink
            test = shrink(n,edges,opt,single,double)
            if test is None:
                return "NO",None
            add, need = test
        scale = 2*sum(abs(v) for v in add)+1
        f = tuple(scale*y+x for x,y in zip(add,face))
        return visit(*_normalize(f,scale*rhs+need),k-1)

    status, M = visit(zero,0,depth)
    if status == "YES":
        assert sorted(v for i in M for v in edges[i][:2]) == list(range(n))
        assert sum(edges[i][2] for i in M)==target
        return status, tuple(original[i] for i in M)
    return status,None


def solve(n, edges, target):
    """Unconditional termination. The bound on the depth depends on n."""
    edges = tuple(edges)
    for k in range(n//2+1):
        result = bounded(n,edges,target,depth=k)
        if result[0] != "UNKNOWN":
            return result
    raise AssertionError("a full matching can be pinned within n/2 steps")
