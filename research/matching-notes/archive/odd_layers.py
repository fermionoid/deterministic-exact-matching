"""Sections 92-93. Disjoint odd free cells with signed integral heights.

solve(n, edges, cells) takes triples (u,v,cost) and pairs (height,vertices).
Output maps each attainable cost to a tuple of actual edge indices.
Any cells of size > 1 have nonpositive height and free internal edges.
Inputs may contain loops or parallel edges. No external dependencies.
"""
from collections import Counter
from itertools import combinations,product

if __package__:
    from .unweighted import maximum
    from .exposure import Shore
    from .exposure_network import network
    from .exposure_paths import traces
else:
    from unweighted import maximum
    from exposure import Shore
    from exposure_network import network
    from exposure_paths import traces


def boxes(S, force_hash=False, stats=None):
    """A cover by candidate boxes. Each true exposure occurs in at least
    one box ALL of whose transversals are true exposures. Some other boxes
    can be unsound. The caller must lift its chosen transversal explicitly.
    """
    d = S.d
    if d < 0:
        return
    if stats is None:
        stats = Counter()
    if d%2==0 and S.complete(frozenset()) is not None:
        yield ()
    if not d:
        return
    P = sorted(S.ports)
    if d==1 and not force_hash:
        yield (tuple(x for x in P if S.complete(frozenset([x])) is not None),)
        return
    # Product of pairwise differences among <= 2*d^3 vertices.
    bound = 8*d**6*(S.n+1).bit_length()+4
    if len(P)<=bound and not force_hash:
        for s in range(1 if d%2 else 2,d+1,2):
            for subset in combinations(P,s):
                if S.complete(frozenset(subset)) is not None:
                    yield tuple((x,) for x in subset)
        return
    T = traces(*network(S),P)
    seen = set()
    for mod in range(1,min(S.n,bound)+1):
        stats['moduli'] += 1
        buckets = {}
        for x in P:
            vals = sorted(set(tuple(sorted({v%mod for v in A})) for A in T[x]))
            for size in range(1,min(d,len(vals))+1):
                for key in combinations(vals,size):
                    buckets.setdefault(key,[]).append(x)
        types = [(tuple(members),len(key),frozenset().union(*key))
                 for key,members in buckets.items()]

        def visit(start,used,load,slots):
            if slots and len(slots)%2==d%2:
                B = tuple(sorted(slots))
                if B not in seen:
                    seen.add(B)
                    stats['hashed boxes'] += 1
                    yield B
            if load==d:
                return
            for j in range(start,len(types)):
                slot,r,support = types[j]
                if load+r<=d and used.isdisjoint(support):
                    yield from visit(j+1,used | support,load+r,slots+(slot,))
        yield from visit(0,frozenset(),0,())


def solve(n, edges, cells, force_hash=False, stats=None):
    if stats is None:
        stats = Counter()
    E = tuple(edges)
    owner, heights = {}, []
    stages = {}
    zero = []
    for i,(h,block) in enumerate(cells):
        block = tuple(block)
        if (not isinstance(h,int) or not len(block)%2 or
                len(block)>1 and h>0):
            raise ValueError("expected odd cells, only singletons positive")
        for v in block:
            if not 0<=v<n or v in owner:
                raise ValueError("invalid partition")
            owner[v] = i
        heights.append(h)
        if h==0:
            zero.extend(block)
        else:
            stages.setdefault(abs(h),[[],[]])[int(h<0)].extend(block)
    if n<0 or len(owner)!=n:
        raise ValueError("incomplete partition")
    for u,v,c in E:
        if u not in owner or v not in owner or not isinstance(c,int) or c<0:
            raise ValueError("invalid edge")
        if u!=v:
            i,j = owner[u],owner[v]
            if c>(0 if i==j else heights[i]+heights[j]):
                raise ValueError("invalid cost for heights")
    K = sum(heights)
    stats['budget'] = K
    if n%2 or K<0:
        return {}
    heights_order = sorted(stages,reverse=True) + [0]
    delta = Counter()
    for h in heights:
        if h:
            delta[abs(h)] += 1 if h>0 else -1
    surplus = 0
    for t in heights_order[:-1]:
        surplus += delta[t]
        if surplus<0:
            return {}
    out = {}

    def table(rows):
        return {v:(j,f) for j,row in enumerate(rows) for v,f in row}

    def lift(tail,history):
        result = list(tail)
        matched = {v for e in tail for v in E[e][:2]}
        for S,orig,lookup,B in reversed(history):
            used = frozenset(lookup[v][0] for v in matched if v in lookup)
            assert len(used)==len(B) and all(len(used.intersection(slot))==1 for slot in B)
            completing = S.complete(used)
            if completing is None:
                stats['failed lifts'] += 1
                return None
            for e in completing:
                a = orig[e]
                result.append(a)
                matched.update(E[a][:2])
        assert len(result)*2==len(matched)==n
        return tuple(result)

    # Iterative stack permits arbitrarily many levels of zero surplus.
    pending = [(0,(),0,())]
    while pending:
        step,rows,total,history = pending.pop()
        t = heights_order[step]
        stats['nodes'] += 1
        if not t:
            if total in out:
                continue
            rows += tuple(((v,0),) for v in zero)
            lookup = table(rows)
            bottom,orig = [],[]
            for e,(u,v,c) in enumerate(E):
                if u in lookup and v in lookup:
                    i,a = lookup[u]
                    j,b = lookup[v]
                    if i!=j and a+b==c:
                        bottom.append((i,j))
                        orig.append(e)
            pm = maximum(len(rows),bottom)
            if len(pm)*2==len(rows):
                ids = lift([orig[e] for e in pm],history)
                if ids is not None:
                    assert sum(E[e][2] for e in ids)==total
                    out[total] = ids
            continue
        pos,neg = stages[t]
        rows += tuple(((v,0),) for v in pos)
        lookup = table(rows)
        index = {v:len(rows)+i for i,v in enumerate(neg)}
        free,orig = [],[]
        for e,(u,v,c) in enumerate(E):
            if v in lookup:
                u,v = v,u
            if v not in index or u==v:
                continue
            if u in lookup:
                i,f = lookup[u]
                if c!=f:
                    continue
            elif u in index:
                i = index[u]
            else:
                continue
            free.append((i,index[v]))
            orig.append(e)
        S = Shore(len(rows)+len(neg),free,range(len(rows)))
        if S.d<0:
            continue
        gap = t-heights_order[step+1]
        # If a solution exists, d_t >= actual exposure, and the sum over
        # the positive integer levels equals K. Empty gaps cost no time.
        for B in boxes(S,force_hash,stats):
            if gap*len(B)>K:
                continue
            hist = history+((S,orig,lookup,B),)
            for p in product(range(gap+1),repeat=len(B)) if B else [()]:
                pay = total+sum(p)
                if pay>K:
                    continue
                fused = tuple(tuple((v,f+bit) for i in slot for v,f in rows[i])
                              for slot,bit in zip(B,p))
                pending.append((step+1,fused,pay,hist))
    return out
