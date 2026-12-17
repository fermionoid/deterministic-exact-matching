"""Exact matching parameterized by the largest exposure on the free graph.

Only ordinary maximum matching, integer flows and subset counts are used.
The exposure rank can be linear in the graph order. See Section 91.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

if __package__:
    from .exposure import Shore
    from .exposure_network import network, rank
else:
    from exposure import Shore
    from exposure_network import network, rank


def traces(sources,rules,ports):
    """At most d^O(d) short sets for each possible endpoint."""
    sources = frozenset(sources)
    d = len(sources)
    W = sources | set(rules)
    reached = set(sources)
    succ = {x:[] for x in W}
    for v,row in rules.items():
        for u in row:
            succ[u].append(v)
    todo = list(sources)
    while todo:
        for v in succ[todo.pop()]:
            if v not in reached:
                reached.add(v)
                todo.append(v)
    live = frozenset(reached)

    @lru_cache(None)
    def closure(seed):
        t = rank(sources,rules,seed)
        if t==d:
            return live
        return seed | frozenset(v for v in live-seed
                                if rank(sources,rules,seed | {v})==t)

    @lru_cache(None)
    def extend(F):
        if F==live:
            return (frozenset(),)
        out = set()
        for u in F:
            if u in sources:
                out.add(frozenset([u]))
            else:
                pred = live.intersection(rules[u])
                if not pred <= F:
                    for tail in extend(closure(F | pred)):
                        out.add(tail | {u})
        return tuple(out)

    out = {}
    for v in sorted(ports):
        if v not in live:
            out[v] = ()
            continue
        opts = {T|{v} for T in extend(closure(frozenset([v])))}
        # Supersets are never needed for a disjointness certificate.
        minimal = []
        for T in sorted(opts,key=lambda S:(len(S),sorted(S))):
            if not any(R <= T for R in minimal):
                minimal.append(T)
        assert all(len(T)<=d for T in minimal)
        out[v] = tuple(minimal)
    return out


class _Family:
    """Keep representatives against all disjointness queries of size <= b."""
    def __init__(self,a,b,stats):
        self.a = a
        self.limits = [(b+1)**(a-j) for j in range(a+1)]
        self.counts = Counter()
        self.rows = []
        self.stats = stats

    def add(self,key,value):
        A = tuple(sorted(key))
        if len(A)>self.a:
            raise AssertionError("token bound exceeded")
        stats = self.stats
        # Small families can use a direct certificate instead of listing
        # all subsets. The transition to counting is optional.
        if len(self.rows) < min(self.limits[-2] if self.a else 1,1024):
            for old,_ in self.rows:
                if old <= key:
                    stats['subset omitted'] += 1
                    return
            self.rows.append((key,value))
            return
        if not self.counts:
            for old,_ in self.rows:
                self._increment(tuple(sorted(old)))
        for j in range(len(A),-1,-1):
            if len(self.rows) < self.limits[j]:
                break
            if any(self.counts[part]>=self.limits[j] for part in combinations(A,j)):
                stats['frequency omitted'] += 1
                return
        self._increment(A)
        self.rows.append((key,value))

    def _increment(self,A):
        for j in range(len(A)+1):
            self.counts.update(combinations(A,j))


def _load_vectors(d,remaining,lower=(1,1)):
    """Pairs of unordered path counts in sorted order. Their sum is <= d."""
    if remaining==0:
        yield ()
        return
    cap = d-2*(remaining-1)
    for i in range(1,cap//2+1):
        for j in range(i,cap-i+1):
            if (i,j)>=lower:
                for seq in _load_vectors(d-i-j,remaining-1,(i,j)):
                    yield ((i,j),)+seq


def _packs(sets,h):
    for items in combinations(sets,h):
        support = frozenset().union(*items)
        labels = frozenset((j,v) for j,T in enumerate(items) for v in T)
        yield labels,support


def solve(n,free,marked,stats=None):
    """Return cost -> (marked edge IDs, free edge IDs). Loops are ignored."""
    marked = tuple(marked)
    N = frozenset(x for u,v,c in marked if u!=v for x in (u,v))
    S = Shore(n,free,N)
    if n%2 or S.d<0:
        return {}
    if stats is None:
        stats = Counter()
    d = S.d
    stats['rank'] = d
    answer = {}
    P = S.complete(frozenset())
    if P is not None:
        answer[0] = ((),P)
    if d<2:
        return answer
    T = traces(*network(S),N)
    stats['traces'] = sum(map(len,T.values()))
    # Each selected trace has <= d tokens. The unused suffix contributes
    # <= d^2 unlabelled tokens, the auxiliary routes <= 2d^4 labelled ones.
    b = 2*d**4+d*d

    @lru_cache(None)
    def packs(v,h):
        return tuple(_packs(T[v],h))

    @lru_cache(None)
    def options(i,j):
        out = {}
        for e,(a,c,w) in enumerate(marked):
            if a==c:
                continue
            for x,y in ([(a,c)] if i==j else [(a,c),(c,a)]):
                for (L,U),(R,V) in product(packs(x,i),packs(y,j)):
                    if not U.isdisjoint(V):
                        continue
                    tags = L | frozenset((h+i,v) for h,v in R)
                    row = tags | frozenset((-1,v) for v in U|V)
                    if w not in out:
                        out[w] = _Family(2*(i+j)*d,b,stats)
                    out[w].add(row,(U|V,e))
        return out

    for k in range(1,min(d//2,len(marked))+1):
        for loads in _load_vectors(d,k):
            stats['patterns'] += 1
            layer = {0:_Family(0,b,stats)}
            layer[0].add(frozenset(),(frozenset(),()))
            shift = 0
            for i,j in loads:
                nxt = {}
                for delta,edges in options(i,j).items():
                    for total,prev in layer.items():
                        val = total+delta
                        for labels,(support,e) in edges.rows:
                            tagged = frozenset((p+shift if p>=0 else p,v)
                                               for p,v in labels)
                            for old,(used,ids) in prev.rows:
                                if not support.isdisjoint(used):
                                    continue
                                if val not in nxt:
                                    nxt[val] = _Family(2*(shift+i+j)*d,b,stats)
                                nxt[val].add(old | tagged,(used|support,ids+(e,)))
                shift += i+j
                layer = nxt
                if not layer:
                    break
            for cost,family in layer.items():
                if cost in answer:
                    continue
                seen = set()
                for key,(used,ids) in family.rows:
                    X = frozenset(v for i in ids for v in marked[i][:2])
                    if X in seen:
                        continue
                    seen.add(X)
                    assert len(X)==2*k
                    stats['completion tests'] += 1
                    match = S.complete(X)
                    if match is not None:
                        answer[cost] = ids,match
                        break
    return answer
