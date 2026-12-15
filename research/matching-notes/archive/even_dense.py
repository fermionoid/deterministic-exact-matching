"""Sections 52–55. Exact matching when each color partitions vertices into
even cliques of order >=4, via exact even subgraphs in bipartite multigraphs.
All edge IDs refer to the original input. No external libraries required.
"""
from collections import defaultdict
from even_small import small


def _split(n,E):
    """Split the two sides into degrees 4 and 6. Keep the input edge order."""
    inc = [[] for _ in range(n)]
    nbr = [[] for _ in range(n)]
    for e,(u,v) in enumerate(E):
        if not 0<=u<n or not 0<=v<n or u==v:
            raise ValueError("invalid edge")
        inc[u].append(e)
        inc[v].append(e)
        nbr[u].append(v)
        nbr[v].append(u)
    side = {}
    out = [[] for _ in E]
    N = 0
    for u,row in enumerate(inc):
        if not row:
            continue
        if len(row)%2 or len(row)<4:
            raise ValueError("positive degrees must be even and >= 4")
        if u not in side:
            side[u] = 0
            order = [u]
            for a in order:
                for b in nbr[a]:
                    if b not in side:
                        side[b] = 1-side[a]
                        order.append(b)
                    elif side[b]==side[a]:
                        raise ValueError("not bipartite")
        i = 0
        while i<len(row):
            size = 6 if len(row)-i==6 else 4
            for e in row[i:i+size]:
                out[e].append(N)
            N += 1
            i += size
    return N,tuple(map(tuple,out))


def _adj(E,active):
    adj = defaultdict(list)
    for e in sorted(active):
        u,v = E[e]
        adj[u].append((v,e))
        adj[v].append((u,e))
    return adj


def _one(E,active,length):
    """Search for a simple cycle of the given length, including digons."""
    if length>len(active):
        return None
    adj = _adj(E,active)
    for start in sorted(adj):
        stack = [(start,(),frozenset([start]))]
        while stack:
            u,path,used = stack.pop()
            for v,e in adj[u]:
                if path and path[-1]==e:
                    continue
                if len(path)+1==length:
                    if v==start:
                        return path+(e,)
                elif v>start and v not in used:
                    stack.append((v,path+(e,),used|{v}))
    return None


def _cycles(E,active):
    """Decompose an even set into simple cycles, in cyclic edge order."""
    active = set(active)
    adj = _adj(E,active)
    while active:
        u = E[min(active)][0]
        pos,path = {},[]
        while u not in pos:
            pos[u] = len(path)
            v,e = next((v,e) for v,e in adj[u] if e in active and
                       (not path or e!=path[-1]))
            path.append(e)
            u = v
        C = tuple(path[pos[u]:])
        active.difference_update(C)
        yield C


def _order(E,C):
    u = next(u for u in E[C[0]] if u in E[C[-1]])
    out = []
    for e in C:
        out.append(u)
        assert u in E[e]
        u = sum(E[e])-u
    assert u==out[0] and len(set(out))==len(C)
    return out


def _repair(N,E,B,short,tail):
    """Repartition an oversized residual cycle using chords from short cycles.
    Returning early is safe: only a subset-sum witness can terminate a round.
    """
    count = 0
    while count<B and tail and short:
        C = max(tail,key=len)
        if len(C)<=N-B or len(C)<4:
            break
        pos = {v:i for i,v in enumerate(_order(E,C))}
        def chords():
            for K in short:
                if not all(u in pos for e in K for u in E[e]):
                    continue
                for e in K:
                    u,v = E[e]
                    i,j = pos[u],pos[v]
                    if (j-i)%len(C)>len(C)//2:
                        i,j = j,i
                    d = (j-i)%len(C)
                    if d>=2:
                        yield K,e,i,d
        pick = next(chords(),None)
        if pick is None:
            break
        K,e,i,d = pick
        short.remove(K)
        tail.remove(C)
        ordered = C[i:]+C[:i]
        tail.append(ordered[d:]+(e,))
        tail.extend(_cycles(E,(set(K)-{e})|set(ordered[:d])))
        count += 1
    return count


def partition(N,E,L):
    """Greedily reserve each short length, then shorten any exceptional cycle."""
    active = set(range(len(E)))
    reserve,short = [],[]
    for length in range(2,2*L+1,2):
        for _ in range(2*L):
            C = _one(E,active,length)
            if C is None:
                break
            reserve.append(C)
            active.difference_update(C)
    B = len(E)-len(active)
    for length in range(2,2*L+1,2):
        while True:
            C = _one(E,active,length)
            if C is None:
                break
            short.append(C)
            active.difference_update(C)
    tail = list(_cycles(E,active))
    swaps = _repair(N,E,B,short,tail)
    return reserve+short+tail,swaps


def _pack(parts,target):
    pred = {0:None}
    for C in sorted(parts,key=len):
        for x in sorted(pred,reverse=True):
            y = x+len(C)
            if y<=target and y not in pred:
                pred[y] = (x,C)
        if target in pred:
            break
    if target not in pred:
        return None
    out = []
    while target:
        target,C = pred[target]
        out.extend(C)
    return tuple(sorted(out))


def even(n,edges,k,stats=None):
    """A k-edge even subgraph, or None. Input must satisfy Section 52."""
    E = tuple(edges)
    if n<0:
        raise ValueError("negative order")
    N,F = _split(n,E)
    m = len(E)
    if stats is not None:
        stats.update(split=N,L=0,swaps=0,method="range")
    if k<0 or k>m or k%2:
        return None
    t = min(k,m-k)
    M = ()
    method = "endpoint"
    if t:
        M = _pack(list(_cycles(F,range(m))),t)
        method = "initial"
        if M is None:
            for L in range(1,t//2+1):
                if stats is not None:
                    stats["L"] = L
                first = _one(F,range(m),2*L)
                if first is not None:
                    remaining = set(range(m))-set(first)
                    M = _pack([first]+list(_cycles(F,remaining)),t)
                    if M is not None:
                        method = "first"
                        break
                parts,swaps = partition(N,F,L)
                if stats is not None:
                    stats["swaps"] += swaps
                M = _pack(parts,t)
                if M is not None:
                    method = "partition"
                    break
            if M is None:
                # Exact fallback always uses the original unsplit edges.
                M = small(n,E,t)
                method = "exterior"
    if stats is not None:
        stats["method"] = method
    if M is None:
        return None
    if k!=t:
        M = tuple(sorted(set(range(m))-set(M)))
    assert len(set(M))==len(M)==k
    deg = [0]*n
    for e in M:
        for u in E[e]:
            deg[u] += 1
    assert not any(z%2 for z in deg)
    return tuple(sorted(M))


def red_count(n,edges,r,stats=None):
    """A perfect matching with r red edges; raise ValueError outside promise."""
    E = tuple(edges)
    if n<0:
        raise ValueError("negative order")
    pairs = [{},{}]
    for e,(u,v,w) in enumerate(E):
        if not 0<=u<n or not 0<=v<n or w not in (0,1):
            raise ValueError("invalid colored edge")
        if u!=v:
            pairs[w].setdefault((min(u,v),max(u,v)),e)
    ids = [[],[]]
    count = 0
    for w in (1,0):
        adj = _adj(tuple(pairs[w]),range(len(pairs[w])))
        label = [-1]*n
        for s in range(n):
            if label[s]>=0:
                continue
            label[s] = count
            block = [s]
            for u in block:
                for v,_ in adj[u]:
                    if label[v]<0:
                        label[v] = count
                        block.append(v)
            if len(block)<4 or len(block)%2 or any(
                    len(adj[u])!=len(block)-1 for u in block):
                raise ValueError("every color component must be an even clique of order >=4")
            count += 1
        ids[w] = label
    U = even(count,list(zip(ids[1],ids[0])),2*r,stats)
    if U is None:
        return None
    red = set(U)
    groups = defaultdict(list)
    for u in range(n):
        w = int(u in red)
        groups[w,ids[w][u]].append(u)
    M = []
    for (w,_),block in groups.items():
        assert not len(block)%2
        M.extend(pairs[w][u,v] for u,v in zip(block[::2],block[1::2]))
    assert len(M)*2==n and sum(E[e][2] for e in M)==r
    return tuple(sorted(M))
