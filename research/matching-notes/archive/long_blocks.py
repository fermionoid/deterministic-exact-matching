"""Certified contraction of equal alternating cycles to four_blocks.

Each block has 2*h vertices per side, and internal edges L_i R_i (blue)
and L_i R_{i+1 mod 2h} (red). A gate ('L', p) allows external departures
only from p and p+h, 0 <= p < h. Gate ('R', p) similarly restricts arrivals.
An external edge is (tail_block, left_index, head_block, right_index, red).
A failed certificate raises Unsupported. It is never reported as NO.
"""
from four_blocks import find_matching as four_match


class Unsupported(ValueError):
    pass


def _potentials(n, edges, h):
    adj = [[] for _ in range(n)]
    for u, _, v, _, w in edges:
        adj[u].append((v, w))
        adj[v].append((u, -w))
    p = [None]*n
    for r in range(n):
        if p[r] is not None:
            continue
        p[r] = 0
        todo = [r]
        while todo:
            u = todo.pop()
            for v, w in adj[u]:
                z = (p[u]+w) % h
                if p[v] is None:
                    p[v] = z
                    todo.append(v)
                elif p[v] != z:
                    raise Unsupported("no phase potential")
    # Rescale by h. Additional integral potentials give costs 0 or 1.
    constraints = []
    for u, _, v, _, w in edges:
        c = (p[u]+w-p[v]) // h
        constraints.extend(((u, v, c), (v, u, 1-c)))
    t = [0]*n
    for _ in range(n):
        changed = False
        for u, v, d in constraints:
            if t[v] > t[u]+d:
                changed = True
                t[v] = t[u]+d
        if not changed:
            break
    else:
        if n:
            raise Unsupported("cannot put the scaled edge costs in {0,1}")
    return [p[v]+h*t[v] for v in range(n)]


def _compress(gates, h, external):
    n = len(gates)
    if not isinstance(h, int) or h < 1:
        raise ValueError("h must be a positive integer")
    for side, k in gates:
        if side not in ('L', 'R') or not 0 <= k < h:
            raise ValueError("invalid gate")
    pairs = []
    adj = [[] for _ in range(n)]
    for edge in external:
        u, i, v, j, c = edge
        if not (0 <= u < n and 0 <= v < n and u != v and c in (0,1)
                and 0 <= i < 2*h and 0 <= j < 2*h):
            raise ValueError("invalid external edge")
        side, p = gates[u]
        if side == 'L' and i % h != p:
            raise Unsupported("departure outside the gate")
        x = (i-p) % h
        left = ((i-x) % (2*h)) // h
        side, p = gates[v]
        if side == 'R' and j % h != p:
            raise Unsupported("arrival outside the gate")
        y = (p-j) % h
        right = ((j+y) % (2*h)) // h
        pairs.append(((u, left, v, right, c+x+y), tuple(edge)))
        adj[u].append(v)
    # Only arcs on directed cycles can be used.
    reach = []
    for r in range(n):
        seen = {r}
        todo = [r]
        while todo:
            for v in adj[todo.pop()]:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        reach.append(seen)
    pairs = [(a,e) for a,e in pairs if a[0] in reach[a[2]]]
    p = _potentials(n, [a for a, _ in pairs], h)
    lookup = {}
    for (u,i,v,j,w), e in pairs:
        q, rem = divmod(w+p[u]-p[v], h)
        assert rem == 0 and q in (0,1)
        lookup[(u,i,v,j,q)] = e
    return lookup


def find_matching(gates, h, external, target):
    """Return an original witness sorted by left endpoint, or None for NO."""
    gates = list(gates)
    n = len(gates)
    lookup = _compress(gates, h, external)
    if target % h:
        return None
    match = four_match(n, lookup, target // h)
    if match is None:
        return None
    result = []
    outgoing = [set() for _ in gates]
    incoming = [set() for _ in gates]
    empty_red = [False]*n
    for e in match:
        u, _, v, _, c = e
        if u == v:
            empty_red[u] = bool(c)
        else:
            orig = lookup[e]
            outgoing[u].add(orig[1])
            incoming[v].add(orig[3])
            result.append(orig)
    for v in range(n):
        red = set()
        if not incoming[v] and empty_red[v]:
            red = set(range(2*h))
        for j in incoming[v]:
            i = j
            while i not in outgoing[v]:
                assert i not in red
                red.add(i)
                i = (i+1) % (2*h)
        for i in range(2*h):
            if i not in outgoing[v]:
                c = int(i in red)
                result.append((v,i,v,(i+c) % (2*h),c))
    assert sum(e[4] for e in result) == target
    return tuple(sorted(result))


def _brute(n, h, edges):
    side = 2*h
    rows = [[] for _ in range(n*side)]
    allowed = set(edges)
    for u in range(n):
        for i in range(side):
            for c in range(2):
                allowed.add((u,i,u,(i+c) % side,c))
    for u,i,v,j,c in allowed:
        rows[u*side+i].append((1 << (v*side+j), c))
    states = {0: 1}
    for row in rows:
        after = {}
        for mask, bits in states.items():
            for col, c in row:
                if not col & mask:
                    after[col | mask] = after.get(col | mask, 0) | (bits << c)
        states = after
    return states[(1 << (side*n))-1], allowed


def _check_local_tables():
    """All allowed exposed-port sets, compared with uncompressed row DP."""
    from itertools import combinations
    count = 0
    for h in range(1,10):
        size = 2*h
        vertices = range(size)
        for k in range(h):
            ports = (k,k+h)
            for side in "LR":
                left, right = (ports,vertices) if side == "L" else (vertices,ports)
                for t in (1,2):
                    for outs in combinations(left,t):
                        for ins in combinations(right,t):
                            count += 1
                            dp = {sum(1 << j for j in ins): 1}
                            for i in vertices:
                                if i in outs:
                                    continue
                                after = {}
                                for mask, bits in dp.items():
                                    for c in (0,1):
                                        col = 1 << ((i+c) % size)
                                        if not mask & col:
                                            key = mask | col
                                            after[key] = after.get(key,0) | (bits << c)
                                dp = after
                            actual = dp.get((1 << size)-1,0)
                            L = {((i-(i-k)%h) % size)//h for i in outs}
                            R = {((j+(k-j)%h) % size)//h for j in ins}
                            expected = 0
                            if len(L) == len(R) == t:
                                cost = sum((i-k)%h for i in outs)+sum((k-j)%h for j in ins)
                                expected = 1 << (cost+h*int(t == 1 and L != R))
                            assert actual == expected, (h,k,side,ins,outs)
    print(count, "local tables checked")


def _self_test():
    from random import Random
    _check_local_tables()
    rng = Random(4862)
    count = 0
    for h in (1,2,3,4):
        for n in (2,3):
            for trial in range(32):
                gates = [(rng.choice("LR"),rng.randrange(h)) for _ in range(n)]
                p = [rng.randrange(h) for _ in range(n)]
                edges = []
                for u, (su, ku) in enumerate(gates):
                    for v, (sv, kv) in enumerate(gates):
                        if u == v:
                            continue
                        for _ in range(12):
                            i = rng.randrange(2*h) if su == "R" else ku+h*rng.randrange(2)
                            j = rng.randrange(2*h) if sv == "L" else kv+h*rng.randrange(2)
                            c = rng.randrange(2)
                            w = (i-ku)%h+(kv-j)%h+c+p[u]-p[v]
                            if w in (0,h):
                                edges.append((u,i,v,j,c))
                bits, allowed = _brute(n,h,edges)
                for t in range(2*n*h+1):
                    m = find_matching(gates,h,edges,t)
                    assert bool((bits >> t) & 1) == (m is not None), (h,gates,edges,t)
                    if m is not None:
                        assert len(m) == n*2*h and all(e in allowed for e in m)
                        assert len({(u,i) for u,i,_,_,_ in m}) == len(m)
                        assert len({(v,j) for _,_,v,j,_ in m}) == len(m)
                        assert sum(e[-1] for e in m) == t
                count += 1
    for gates, edges in [
            ([('L',0),('L',0)], [(0,0,1,0,1),(1,0,0,0,0)]),
            ([('R',0),('L',0),('R',0),('L',0)],
             [(0,1,1,1,1),(0,0,3,0,0),(2,1,3,1,1),(2,0,1,0,0),
              (1,0,0,0,1),(3,0,2,0,1)])]:
        try:
            find_matching(gates,2,edges,1)
        except Unsupported:
            pass
        else:
            raise AssertionError("unsupported input should not be labelled NO")
    print(count, "graphs, all targets and witnesses checked; 2 rejection checks")


if __name__ == "__main__":
    _self_test()
