"""Exact matching as double words with a single alternating orbit."""
from operator import index
from double_word import Word, _parts
from odd_permutation import reduce_graph, paths


def cycles(p):
    left = set(range(len(p)))
    while left:
        head = v = next(iter(left))
        row = []
        while v in left:
            row.append(v)
            left.remove(v)
            v = p[v]
        if v != head:
            raise ValueError("not a permutation")
        yield tuple(row)


def tour(p):
    """q and p^{-1}q are both long cycles. Requires p even."""
    n = len(p)
    if not n:
        raise ValueError("empty index set")
    a, b = list(range(n)), list(p)
    ai, bi = list(a), [0]*n
    for i, j in enumerate(p):
        bi[j] = i
    right = list(range(n))
    out = [-1]*n
    for i in range(n):
        if len(right) == 1:
            out[i] = right[0]
            break
        pos = next((k for k in range(min(3, len(right))) if right[k] not in (a[i], b[i])), None)
        if pos is None:
            raise ValueError("odd permutation")
        j = out[i] = right[pos]
        right[pos] = right[-1]
        right.pop()
        for match, inv in ((a, ai), (b, bi)):
            u, v = inv[j], match[i]
            match[u] = v
            inv[v] = u
    return tuple(out)


def _components(core):
    inst = core.instance
    color = _parts(inst.n, inst.edges)
    if color == ():
        return _components(reduce_graph(1, (), 0))
    w = 2*inst.q + 1
    h = w*inst.n
    B = inst.B
    side = None
    if color is not None:
        ends = [[(v+1)*w-1 for v in range(inst.n) if color[v] == s] for s in (0,1)]
        B = tuple((a,b) for a,b in B if a%w != w-1 or b%w != w-1) + tuple(zip(*ends))
        side = tuple(color[i//w] ^ ((i%w)&1) for i in range(h))
    rows, need, start = [], [[], []], []
    nxt = h
    for flag, forest in enumerate((inst.A, B)):
        for row in paths(h, forest):
            if len(row)%2:
                assert not flag
                if row[-1]%w != 0:
                    row = row[::-1]
                assert row[-1]%w == 0
                # This endpoint is L_0. If length three, the old input edge
                # will be the middle edge after extension.
                s = (side[row[-1]] ^ 1) if side is not None else sum(map(len,need))%2
                need[s].append(nxt)
                row += (nxt,)
                nxt += 1
            rows.append(row)
            if side is not None:
                start.append(side[row[0]] ^ flag)
    assert len(need[0]) == len(need[1])
    for x,y in zip(*need):
        z = [x]+list(range(nxt,nxt+inst.t-1))+[y]
        nxt += inst.t-1
        for a,b in zip(z,z[1:]):
            rows.append((a,b))
            if side is not None:
                start.append(1)
    return core, rows, start, nxt


def _orient(rows, start):
    at, middle = {}, {}
    for i, row in enumerate(rows):
        if len(row) == 4:
            x,y = row[1:3]
            assert x not in middle and y not in middle
            middle[x], middle[y] = y,x
        else:
            assert len(row) == 2
        for h, x in enumerate((row[0], row[-1])):
            at.setdefault(x,[]).append(2*i+h)
    mate = [-1]*(2*len(rows))
    for x, ends in at.items():
        if x in middle:
            u, = ends
            v, = at[middle[x]]
        else:
            u, v = ends
        mate[u],mate[v] = v,u
    assert all(v>=0 for v in mate)
    if not start:
        start = [-1]*len(rows)
        for i in range(len(rows)):
            if start[i]!=-1:
                continue
            u = 2*i
            while start[u//2]==-1:
                start[u//2] = 1-(u%2)
                u = mate[u^1]
    # Orient all components from side 1 to side 0. A terminal on 0 is
    # followed, via its mate, by a terminal on 1.
    A, p = [], []
    for i, row in enumerate(rows):
        A.append(row if start[i] else row[::-1])
        j, side = divmod(mate[2*i+start[i]], 2)
        assert side != start[j]
        p.append(j)
    return A, p


def build_orbit(n, edges, r):
    core, rows, start, nxt = _components(reduce_graph(n, edges, r))
    d = core.instance.t
    A, p = _orient(rows, start)
    if (len(p)-sum(1 for _ in cycles(p)))%2:
        c = d+2
        base = len(A)
        for i in range(c):
            A.append((nxt+i, nxt+(i+1)%c))
            p.append(base+(i+1)%c)
        nxt += c
    q = tour(p)
    L = 2*d+3
    anchor = nxt
    nxt += 1
    W = [anchor]
    j = 0
    for k in range(len(A)+1):
        for i in range(L):
            W.extend((nxt+i,nxt+(i-1)%L))
        nxt += L
        if k < len(A):
            W.extend(A[j])
            j = q[j]
    W.append(anchor)
    assert j == 0
    return Word(tuple(W), d, core, L)
