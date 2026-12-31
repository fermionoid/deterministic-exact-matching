"""Construct costs, witnesses, and an exceptional vertex set. No external dependencies."""
from collections import deque
from dataclasses import dataclass
from heapq import heappop, heappush
from itertools import product
from math import comb


@dataclass
class Certificate:
    n: int
    cutoff: int
    scale: int
    tables: dict
    deleted: set
    witnesses: dict


def layered(n, arcs, d, excluded):
    out = [[] for _ in range((d + 1) * n)]
    for e, (a, b, cost) in enumerate(arcs):
        if a in excluded or b in excluded:
            continue
        for j in range(d + 1 - cost):
            out[j*n+a].append(((j+cost)*n+b, e))
    return out


def shortest(out, n, weight, start, end, banned=frozenset(), full=False):
    if start in banned or end in banned:
        return {}, None
    dist = {start: weight[start % n]}
    pred = {}
    heap = [(dist[start], start)]
    while heap:
        val, u = heappop(heap)
        if dist[u] < val:
            continue
        if not full and u == end:
            break
        for v, e in out[u]:
            if v in banned:
                continue
            new = val + weight[v % n]
            if v not in dist or dist[v] > new:
                dist[v] = new
                pred[v] = (u, e)
                heappush(heap, (new, v))
    if end not in dist:
        return dist, None
    path = []
    while end != start:
        end, e = pred[end]
        path.append(e)
    return dist, tuple(reversed(path))


def light_cycle(n, graph, d, cost):
    best = None
    for s in range(n):
        end = n*d+s
        dist, path = shortest(graph, n, cost, s, end)
        if path is not None:
            candidate = (dist[end] - cost[s], path)
            if best is None or candidate < best:
                best = candidate
    return best


def grid_cut(n, graph, d, b, w):
    # The offset 0 is the right endpoint W of the last half-open segment.
    C = 4*b*(d+1)
    W = sum(w)
    horizon = 1 + comb(2*C+1, 3)
    def run(D):
        weight = [4*b*D*x for x in w]
        deleted = set()
        for step in range(2*C+1):
            for s in range(n):
                dist, route = shortest(graph, n, weight, s, n*d+s, deleted, True)
                if route is not None:
                    break
            else:
                return {x % n for x in deleted}
            if step == 2*C:
                return None
            # Half-open intervals (a,t] on the circle of circumference W.
            intervals = [(val-weight[x%n], val, x) for x, val in dist.items()]
            events = {0: 0}
            count0 = 0
            for l, r, _ in intervals:
                if r-l >= W:
                    count0 += 1
                    continue
                count0 += r//W > l//W
                events[l%W] = events.get(l%W, 0)+1
                events[r%W] = events.get(r%W, 0)-1
            current = count0
            optimum = (count0, 0)
            for off in sorted(events):
                optimum = min(optimum, (current, off))
                current += events[off]
            size, off = optimum
            kill = {x for l, r, x in intervals if (r-off)//W > (l-off)//W}
            if size != len(kill) or not 1 <= size <= C*D:
                raise ArithmeticError("invalid layer sweep")
            deleted.update(kill)
    result = run(1)
    if result is None:
        result = run(horizon)
    if result is None:
        raise ArithmeticError("too many paths across the distance grid")
    return result


def free_reroute(n, arcs, choices):
    """Select all positive arcs and match their heads to their tails through free paths."""
    selected = tuple(e for w in choices for e in w if arcs[e][2])
    need = len(selected)
    tails = {arcs[e][0] for e in selected}
    heads = {arcs[e][1] for e in selected}
    if len(heads) != need or len(tails) != need:
        return None
    s, t = 2*n, 2*n+1
    adj = [[] for _ in range(t+1)]
    to, live = [], []
    def add(u, v):
        i = len(to)
        adj[u].append(i)
        adj[v].append(i+1)
        to.extend((v, u))
        live.extend((True, False))
        return i
    for v in range(n):
        add(2*v, 2*v+1)
        if v in heads:
            add(s, 2*v)
        if v in tails:
            add(2*v+1, t)
    refs = [(e, add(2*u+1, 2*v)) for e, (u, v, c) in enumerate(arcs) if c == 0]
    for _ in range(need):
        prev = {s: None}
        todo = deque([s])
        while todo and t not in prev:
            u = todo.popleft()
            for i in adj[u]:
                v = to[i]
                if live[i] and v not in prev:
                    prev[v] = i
                    todo.append(v)
        if t not in prev:
            return None
        v = t
        while v != s:
            i = prev[v]
            live[i], live[i^1] = False, True
            v = to[i^1]
    return tuple(sorted(selected + tuple(e for e, i in refs if not live[i])))


def sums(k, tables):
    dec = {0: ()}
    for d in tables:
        for h in range(d, k+1):
            if h-d in dec and h not in dec:
                dec[h] = dec[h-d]+(d,)
    return dec


def witness(n, arcs, tables, parts):
    if not parts:
        return ()
    if len(parts) == 1:
        return tables[parts[0]][0]
    # A positive original arc stands for an indivisible directed chain of unit arcs.
    menus = [tuple(dict.fromkeys(tables[a])) for a in parts]
    for picked in product(*menus):
        ans = free_reroute(n, arcs, picked)
        if ans is not None:
            return ans
    return None


def trial(n, arcs, k, b):
    q = (n+1).bit_length()
    deleted = set()
    tables = {}
    found = {0: ()}
    for d in range(1, k+1):
        if d in found:
            continue
        graph = layered(n, arcs, d, deleted)
        w = [int(v not in deleted) for v in range(n)]
        samples = []
        for _ in range(4*b*q):
            shortest_one = light_cycle(n, graph, d, w)
            if shortest_one is None:
                break
            length, cycle = shortest_one
            if 4*b*length > sum(w):
                deleted.update(grid_cut(n, graph, d, b, w))
                break
            samples.append(cycle)
            for e in cycle:
                w[arcs[e][0]] *= 2
        else:
            tables[d] = samples
            for h, parts in sums(k, tables).items():
                if h in found:
                    continue
                answer = witness(n, arcs, tables, parts)
                if answer is None:
                    return None
                found[h] = answer
    return Certificate(n, k, b, tables, deleted, found)


def _compact(n, arcs, k):
    if any(type(z) != int or z < 0 for z in (n, k)):
        raise ValueError("n,k must be nonnegative integers")
    used = set()
    arcs = tuple(arcs)
    for u, v, c in arcs:
        if any(type(z) != int for z in (u, v, c)) or not (0 <= u < n and 0 <= v < n and c >= 0):
            raise ValueError("invalid arc")
        used.update((u,v))
    ids = sorted(used)
    rank = {v: j for j, v in enumerate(ids)}
    return ids, rank, tuple((rank[u], rank[v], c) for u, v, c in arcs)


def certify(n, arcs, k):
    """arcs[e]=(from,to,fee) uses zero-based vertices. Fees must be nonnegative integers."""
    ids, _, compact = _compact(n, arcs, k)
    b = 1
    while True:
        result = trial(len(ids), compact, k, b)
        if result is not None:
            result.n = n
            result.deleted = {ids[i] for i in result.deleted}
            return result
        b *= 2


def verify(arcs, cert, *, n=None, k=None):
    """Check the inclusions and generator samples. Supply n and k to bind to an external instance."""
    try:
        return _check(arcs, cert, n, k)
    except (TypeError, AttributeError, ValueError, KeyError, IndexError):
        return False


def _check(arcs, cert, n, k):
    n = cert.n if n is None else n
    k = cert.cutoff if k is None else k
    if type(cert.n) != int or type(cert.cutoff) != int or n != cert.n or k != cert.cutoff:
        return False
    ids, rank, arcs = _compact(n, arcs, k)
    b = cert.scale
    if type(b) != int or b <= 0 or b & (b-1):
        return False
    if not isinstance(cert.deleted, (set, frozenset)) or not isinstance(cert.tables, dict) or not isinstance(cert.witnesses, dict):
        return False
    if any(type(v) != int or v not in rank for v in cert.deleted):
        return False
    T = {rank[v] for v in cert.deleted}
    L = 4*b*(len(ids)+1).bit_length()
    if any(type(d) != int or not 1 <= d <= k for d in cert.tables):
        return False
    if any(type(d) != int or not 0 <= d <= k for d in cert.witnesses):
        return False
    if set(sums(k, cert.tables)) != set(cert.witnesses):
        return False
    def route(h, edges, simple):
        if not isinstance(edges, (list, tuple)) or any(type(e) != int or not 0 <= e < len(arcs) for e in edges):
            return None
        if sum(arcs[e][2] for e in edges) != h:
            return None
        X = [arcs[e][0] for e in edges]
        Y = [arcs[e][1] for e in edges]
        if set(X) != set(Y) or len(set(X)) != len(X) or (simple and X[1:]+X[:1] != Y):
            return None
        return X
    for h, chosen in cert.witnesses.items():
        if route(h, chosen, False) is None:
            return False
    for d, table in cert.tables.items():
        if not isinstance(table, (list, tuple)) or len(table) != L:
            return False
        occ = {}
        for edges in table:
            points = route(d, edges, True)
            if not points:
                return False
            for v in points:
                occ[v] = occ.get(v, 0)+1
                if occ[v]*b >= L:
                    return False
    a = len(ids)
    graph = layered(a, arcs, k, T)
    for s in range(a):
        seen = {s}
        stack = [s]
        while stack:
            for v, _ in graph[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if any(v % a == s and v//a not in cert.witnesses for v in seen):
            return False
    return True
