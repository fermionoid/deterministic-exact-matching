"""One shared junction. Non-affine costs with unit events on each step.

prices(verified_description) returns {actual cost: original witness} or None
if this theorem does not apply. All forward costs are relative to the tail
diagonal. Events may have either sign in the same link.
"""
from dataclasses import dataclass, replace
from itertools import chain

from rank_cut import matching
from port_network import _sparse_optimal, identifications


@dataclass
class Arm:
    path: list
    slope: int
    left: int
    right: int
    events: dict
    neutral: list

    @property
    def fixed_left(self):
        return bool(self.events) and self.left==0

    @property
    def fixed_right(self):
        return bool(self.events) and self.right==len(self.path)-1


def _parse(g,path):
    slope,events,marked,neutral = 0,{},[],[]
    for pos,(a,b) in enumerate(zip(path,path[1:])):
        step = g.steps[a,b]
        costs = {e:g.edges[e][2]-g.edges[g.diagonal[g.edges[e][0]]][2] for e in step}
        for base in sorted(set(costs.values())):
            changed = [e for e,c in costs.items() if c!=base]
            if any(abs(costs[e]-base)!=1 for e in changed):
                continue
            if (len({g.edges[e][0] for e in changed})>1 and
                len({g.edges[e][1] for e in changed})>1):
                continue
            rows = set(g.groups[a])
            cols = {g.edges[g.diagonal[i]][1] for i in g.groups[b]}
            pm = matching(rows,cols,((g.edges[e][0],g.edges[e][1],e)
                                     for e in step if costs[e]==base))
            if pm is None:
                continue
            neutral.append(pm)
            if changed:
                events.update({e:costs[e]-base for e in changed})
                marked.append(pos)
            slope+=base
            break
        else:
            return None
    if not marked:
        return Arm(path,slope,0,0,{},neutral)
    first,after = marked[0],marked[-1]+1
    left = first if first>=g.width-1 else 0
    right = after if len(path)-1-after>=g.width-1 else len(path)-1
    return Arm(path,slope,left,right,events,neutral)


def _open_optimum(g,arm,t,sign):
    """Optimize the signed sum at throughput t with free entrance and exit."""
    walk = arm.path[arm.left:arm.right+1]
    L = list(chain.from_iterable(g.groups[v] for v in walk[:-1]))
    R = list(chain.from_iterable(g.groups[v] for v in walk[1:]))
    row = {v:i for i,v in enumerate(L)}
    col = {g.edges[g.diagonal[v]][1]:i for i,v in enumerate(R)}
    assert len(row)==len(col)==len(L)
    ids = [g.diagonal[i] for s in walk[1:-1] for i in g.groups[s]]
    for u,v in zip(walk,walk[1:]):
        ids.extend(g.steps[u,v])
    E = [(row[g.edges[e][0]],col[g.edges[e][1]],-sign*arm.events.get(e,0)) for e in ids]
    for j in range(len(L),len(L)+g.width-t):
        E.extend((i,j,0) for i in range(g.width))
        E.extend((j,i,0) for i in range(len(L)-g.width,len(L)))
    pm = _sparse_optimal(len(L)+g.width-t,E)
    if pm is None:
        raise ArithmeticError("unexpected missing path family")
    chosen = {ids[e] for e in pm if e<len(ids)}
    return [[e for e in g.steps[u,v] if e in chosen] for u,v in zip(walk,walk[1:])]


def _templates(g,arm,t,mate):
    """For each gain, remember just one choice on the central segment."""
    if not t or not arm.events:
        return {0:((),(),())}
    out = {}
    for sign in (-1,1):
        optimum = _open_optimum(g,arm,t,sign)
        cap = sum(arm.events.get(e,0) for row in optimum for e in row)
        assert cap*sign >= 0
        starts = tuple(g.edges[e][0] for e in optimum[0])
        assert len(starts)==t
        for want in range(0,cap+sign,sign):
            active,remaining,taken = set(starts),want,[]
            for offset,row in enumerate(optimum):
                if remaining:
                    use = row
                else:
                    use = [e for e in arm.neutral[arm.left+offset] if g.edges[e][0] in active]
                assert {g.edges[e][0] for e in use}==active and len(use)==t
                active = {mate[g.edges[e][1]] for e in use}
                remaining -= sum(arm.events.get(e,0) for e in use)
                taken.extend(use)
            assert not remaining
            out[want] = (starts,tuple(sorted(active)),tuple(taken))
    return out


def prices(g):
    if len(g.junctions)!=1:
        return None
    arms = [_parse(g,path) for path in g.links]
    if any(a is None for a in arms):
        return None
    if sum(a.fixed_left+a.fixed_right for a in arms)>1:
        return None
    mate = {g.edges[e][1]:i for i,e in enumerate(g.diagonal)}
    base = sum(g.edges[e][2] for e in g.diagonal)
    dp = {(0,base):()}
    for arm in arms:
        temp = [_templates(g,arm,t,mate) for t in range(g.width+1)]
        nxt = {}
        for (used,cost),prev in dp.items():
            for t in range(g.width+1-used):
                for k,local in temp[t].items():
                    key = used+t,cost+t*arm.slope+k
                    nxt.setdefault(key,prev+((t,local),))
        dp = nxt
    ports = g.groups[g.junctions[0]]
    ans = {}
    for (num,cost),pieces in dp.items():
        if cost in ans:
            continue
        fixed = set()
        for a,(t,(st,en,ids)) in zip(arms,pieces):
            if a.fixed_left:
                fixed.update(st)
            if a.fixed_right:
                fixed.update(en)
        active = list(sorted(fixed))+[v for v in ports if v not in fixed][:num-len(fixed)]
        def allocate(left):
            free = list(active)
            groups = [None]*len(arms)
            for i,(a,(t,(st,en,ids))) in enumerate(zip(arms,pieces)):
                locked = a.fixed_left if left else a.fixed_right
                if locked:
                    groups[i] = list(st if left else en)
                    free = [v for v in free if v not in groups[i]]
            for i,(t,_) in enumerate(pieces):
                if groups[i] is None:
                    groups[i],free = free[:t],free[t:]
            assert not free
            return groups
        pm = list(g.diagonal)
        for s,z,a,(t,(st,en,ids)) in zip(allocate(True),allocate(False),arms,pieces):
            if not t:
                continue
            if not a.events:
                fill = g.route(a.path,s,z)
            else:
                fill = list(ids)
                if a.left:
                    fill.extend(g.route(a.path[:a.left+1],s,st))
                if a.right<len(a.path)-1:
                    fill.extend(g.route(a.path[a.right:],en,z))
            for e in fill:
                pm[g.edges[e][0]] = e
        g.check(pm,cost)
        ans[cost] = tuple(pm)
    return ans


def _cuts(g):
    if len(g.links)!=1 or len(g.junctions)!=1:
        yield g
        return
    layers = g.links[0][:-1]
    for k in range(len(layers)):
        path = layers[k:]+layers[:k]+[layers[k]]
        yield replace(g,junctions=[layers[k]],links=[path])


def spectrum(n, edges):
    """Try both shores and every permissible cut on a connected port graph.

    The input shores can be ordered arbitrarily. Witnesses are sorted by
    the input's original left indices, with the original input edge IDs.
    None means no checked description passed, never infeasibility.
    """
    edges = list(edges)
    swapped = [(j,i,w) for i,j,w in edges]
    for m in range(2,n+1):
        if n%m or n<m*(m+2):
            continue
        for E in (edges,swapped):
            for g in identifications(n,E,m):
                for h in _cuts(g):
                    ans = prices(h)
                    if ans is not None:
                        return {v:tuple(sorted(pm,key=lambda e: edges[e][0]))
                                for v,pm in ans.items()}
    return None
