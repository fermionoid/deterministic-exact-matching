"""Recover a network from one connected bipartite port graph.

Input edges are (left id, right id, integer cost), on [0,n) per shore.
Neither the matching of diagonal edges nor any partition is supplied.
identifications() yields only checked descriptions, ignoring costs.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from heapq import heappush, heappop
from math import gcd, lcm

from rank_cut import matching, distances
from threshold_lattice import _optimal
from spectrum_monoid import bounds


def _sparse_optimal(n, edges):
    """Shortest augmentations with dual potentials on a sparse square graph."""
    adj = [[] for _ in range(n)]
    for e,(i,j,w) in enumerate(edges):
        adj[i].append((j,w,e))
    dual_left,dual_right = [0]*n, [0]*n
    own,take = [-1]*n,[-1]*n
    for root in range(n):
        if not adj[root]:
            return None
        dual_left[root] = min(w-dual_right[j] for j,w,_ in adj[root])
        rows,cols,via,heap = {},{},{},[]
        i,d = root,0
        while True:
            rows[i]=d
            for j,w,e in adj[i]:
                if j in cols:
                    continue
                dist = d+w-dual_left[i]-dual_right[j]
                if j not in via or via[j][0]>dist:
                    via[j]=(dist,e)
                    heappush(heap,(dist,j))
            while heap and heap[0][1] in cols:
                heappop(heap)
            if not heap:
                return None
            d,j = heappop(heap)
            cols[j]=d
            if own[j]<0:
                break
            i = own[j]
        for a,x in rows.items():
            dual_left[a]+=d-x
        for b,x in cols.items():
            dual_right[b]-=d-x
        while True:
            e = via[j][1]
            i = edges[e][0]
            old,take[i],own[j] = take[i],e,i
            if i == root:
                break
            j = edges[old][1]
    return tuple(take)


def _components(n, edges, used):
    adj = [[] for _ in range(2*n)]
    for e in used:
        i,j,_ = edges[e]
        adj[i].append(j+n)
        adj[j+n].append(i)
    part, blocks = [-1]*(2*n), []
    for s in range(2*n):
        if part[s] != -1:
            continue
        i = len(blocks)
        part[s] = i
        queue = [s]
        for u in queue:
            for v in adj[u]:
                if part[v] < 0:
                    part[v] = i
                    queue.append(v)
        blocks.append(queue)
    return part, blocks


def _scc(adj):
    n = len(adj)
    rev = [[] for _ in range(n)]
    for i,row in enumerate(adj):
        for j in row:
            rev[j].append(i)
    seen,order = set(),[]
    for s in range(n):
        if s in seen:
            continue
        stack = [(s,0)]
        seen.add(s)
        while stack:
            i,k = stack[-1]
            if k == len(adj[i]):
                order.append(i)
                stack.pop()
            else:
                j = adj[i][k]
                stack[-1] = i,k+1
                if j not in seen:
                    seen.add(j)
                    stack.append((j,0))
    label = [-1]*n
    for s in reversed(order):
        if label[s] >= 0:
            continue
        queue = [s]
        label[s] = s
        for i in queue:
            for j in rev[i]:
                if label[j] < 0:
                    queue.append(j)
                    label[j] = s
    return label


def _allowed(n, edges, pm):
    """IDs of all edges in a minimum face, using one optimal matching."""
    owner = {edges[e][1]:i for i,e in enumerate(pm)}
    arcs = [(i,owner[j],c-edges[pm[i]][2],1) for i,j,c in edges]
    dist,_ = distances(n,arcs)
    tight = [[] for _ in range(n)]
    live = []
    for e,(i,j,c,_) in enumerate(arcs):
        if dist[i]+c == dist[j]:
            tight[i].append(j)
            live.append((i,j,e))
    label = _scc(tight)
    return {e for i,j,e in live if label[i]==label[j]}


def _add(dest, src, scale):
    for k,x in src.items():
        y = dest.get(k,0) + scale*x
        if y:
            dest[k] = y
        else:
            dest.pop(k,None)


def _insert(rows, vec):
    # Fraction-free elimination, normalize the content after every update.
    while vec:
        k = min(vec)
        if k not in rows:
            if vec[k] < 0:
                vec = {i:-a for i,a in vec.items()}
            rows[k] = vec
            return
        a, b = rows[k][k], vec[k]
        if a != 1:
            vec = {i:a*x for i,x in vec.items()}
        _add(vec,rows[k],-b)
        d = gcd(*vec.values())
        if d > 1:
            vec = {i:x//d for i,x in vec.items()}


def short_objective(n, edges, limit):
    """One integral lexicographic objective annihilating every short walk.

    Use one BFS tree per root. Tree distances on an h-cycle give fundamental
    walks of length <= h for each of its edges. Remove a fixed spanning tree
    from the coordinate list (edge objectives modulo vertex potentials).
    """
    adj = [[] for _ in range(2*n)]
    for e,(i,j,c) in enumerate(edges):
        adj[i].append((n+j,e))
        adj[n+j].append((i,e))
    tree, queue, seen = set(),[0],{0}
    for i in queue:
        for j,e in adj[i]:
            if j not in seen:
                seen.add(j)
                tree.add(e)
                queue.append(j)
    if len(seen) != 2*n:
        raise ValueError("input must be connected")
    rows, cache = {},set()
    for root in range(2*n):
        dist, via, queue = {root:0}, {root:{}}, [root]
        for u in queue:
            if 2*dist[u] > limit:
                continue
            for v,e in adj[u]:
                if v not in dist:
                    dist[v] = dist[u]+1
                    via[v] = path = via[u].copy()
                    if e not in tree:
                        path[e] = 1 if u<n else -1
                    queue.append(v)
                elif u < n and dist[v]+dist[u]+1 <= limit:
                    vec = via[u].copy()
                    _add(vec,via[v],-1)
                    if e not in tree:
                        _add(vec,{e:1},1)
                    if vec:
                        key = tuple(sorted(vec.items()))
                        if key not in cache:
                            cache.add(key)
                            _insert(rows,vec)
    # Solve for pivot coordinates as linear forms in the free coordinates.
    forms = {e:{e:1} for e in range(len(edges)) if e not in tree and e not in rows}
    free = list(forms)
    for p in sorted(rows,reverse=True):
        out = {}
        for e,x in rows[p].items():
            if p!=e:
                _add(out,forms[e],-Fraction(x,rows[p][p]))
        forms[p] = out
    den = 1
    for f in forms.values():
        for q in f.values():
            den = lcm(den,q.denominator)
    bound = max([1]+[abs(int(q*den)) for f in forms.values() for q in f.values()])
    radix = 2*n*bound+2
    coeff = {e:radix**i for i,e in enumerate(free)}
    cost = [0]*len(edges)
    for edge,form in forms.items():
        cost[edge] = sum(int(x*den)*coeff[i] for i,x in form.items())
    return cost


@dataclass
class PortGraph:
    n: int
    edges: list
    width: int
    diagonal: list     # edge ID by left index
    groups: list       # for each layer its left indices
    steps: dict        # (source layer,destination layer) -> edge IDs
    junctions: list
    links: list        # layer walks, endpoints included

    def active_links(self):
        adj = [[] for _ in self.groups]
        for a in self.links:
            adj[a[0]].append(a[-1])
        lab = _scc(adj)
        return [a for a in self.links if lab[a[0]]==lab[a[-1]]]

    def projection(self):
        """Return constant, small graph and links or None if cost check fails."""
        live = self.active_links()
        ind = {v:i for i,v in enumerate(self.junctions)}
        adj = defaultdict(list)
        for path in live:
            for a,b in zip(path,path[1:]):
                for e in self.steps[a,b]:
                    i,j,w = self.edges[e]
                    adj[i].append((self.n+j,w))
                    adj[self.n+j].append((i,w))
        pot = {}
        for s in adj:
            if s in pot:
                continue
            pot[s] = 0
            queue = [s]
            for i in queue:
                for j,w in adj[i]:
                    if j not in pot:
                        pot[j] = w-pot[i]
                        queue.append(j)
                    if pot[i]+pot[j] != w:
                        return None
        price = {}
        for v in {v for p in live for v in p}:
            values = set()
            for i in self.groups[v]:
                _,j,w = self.edges[self.diagonal[i]]
                values.add(w-pot[i]-pot[j+self.n])
            if len(values)!=1:
                return None
            price[v] = values.pop()
        small = [(j,j,0) for j in range(len(ind))]
        for p in live:
            small.append((ind[p[0]],ind[p[-1]],-sum(price[v] for v in p[:-1])))
        base = sum(self.edges[i][2] for i in self.diagonal)
        return base,small,live

    def route(self, path, starts, ends):
        """Select path and internal idle edges using a bipartite matching."""
        inside = [i for v in path[1:-1] for i in self.groups[v]]
        rows = set(inside) | set(starts)
        cols = {self.edges[self.diagonal[i]][1] for i in inside+list(ends)}
        ids = [self.diagonal[i] for i in inside]
        for a,b in zip(path,path[1:]):
            ids.extend(self.steps[a,b])
        result = matching(rows,cols,((self.edges[e][0],self.edges[e][1],e) for e in ids))
        if result is None or len(result)!=len(rows):
            raise ValueError("path cannot be routed")
        return result

    def check(self, ans, value):
        if (len(ans)!=self.n or any(type(e) is not int or e<0 or e>=len(self.edges) for e in ans)
            or {self.edges[e][0] for e in ans}!=set(range(self.n))
            or {self.edges[e][1] for e in ans}!=set(range(self.n))
            or sum(self.edges[e][2] for e in ans)!=value):
            raise ValueError("invalid certificate")

    def recover(self, paths, pack, value):
        k = len(self.junctions)
        counts = [0]*len(paths)
        for pm in pack:
            for edge in pm:
                if edge>=k:
                    counts[edge-k]+=1
        left, right = defaultdict(int),defaultdict(int)
        ans = list(self.diagonal)
        for path,t in zip(paths,counts):
            if not t:
                continue
            s,z = path[0],path[-1]
            starts = self.groups[s][left[s]:left[s]+t]
            ends = self.groups[z][right[z]:right[z]+t]
            left[s]+=t
            right[z]+=t
            if len(starts)!=t or len(ends)!=t:
                raise ValueError("overflow")
            for e in self.route(path,starts,ends):
                ans[self.edges[e][0]]=e
        self.check(ans,value)
        return tuple(ans)

    def costs(self):
        data = self.projection()
        if data is None:
            return None
        base,small,paths = data
        info = bounds(len(self.junctions),small)
        proven,maybe = info.repeated(self.width)
        yes = {base+v:self.recover(paths,p,base+v) for v,p in proven.items()}
        return yes,{base+v for v in maybe}


def _step_ok(width,edges,ids):
    L = sorted({edges[e][0] for e in ids})
    R = sorted({edges[e][1] for e in ids})
    if len(L)!=width or len(R)!=width:
        return False
    row, col = {v:i for i,v in enumerate(L)}, {v:i for i,v in enumerate(R)}
    local = [(row[edges[e][0]],col[edges[e][1]],0) for e in ids]
    if len(_components(width,local,range(len(ids)))[1])!=1:
        return False
    pm = _optimal(width,local)
    return pm is not None and len(_allowed(width,local,pm))==len(ids)


def _identify(n,edges,m):
    if n%m or n < m*(m+2):
        return None
    objective = short_objective(n,edges,2*m+2)
    prices = [(i,j,c) for (i,j,w),c in zip(edges,objective)]
    pm = _sparse_optimal(n,prices)
    if pm is None:
        return None
    allowed = _allowed(n,prices,pm)
    part,blocks = _components(n,edges,allowed)
    if any(len(b) not in (2,2*m) for b in blocks):
        return None
    active = [len(blocks[t])!=2 for t in part]
    candidates = [[] for _ in range(n)]
    for e,(i,j,w) in enumerate(edges):
        if (not active[i] and e in allowed) or (active[i] and active[n+j] and e not in allowed):
            candidates[i].append(e)
    if any(len(z)!=1 for z in candidates):
        return None
    diagonal = [z[0] for z in candidates]
    mate = {edges[e][1]:i for i,e in enumerate(diagonal)}
    if len(mate)!=n:
        return None
    forward = sorted(set(range(len(edges)))-set(diagonal))
    component,_ = _components(n,edges,forward)
    groups, name, layer = [],{},[]
    for i,e in enumerate(diagonal):
        key = component[i],component[n+edges[e][1]]
        if key not in name:
            name[key]=len(groups)
            groups.append([])
        layer.append(name[key])
        groups[layer[-1]].append(i)
    if any(len(z)!=m for z in groups):
        return None
    out,inc,steps = [[] for _ in groups],[[] for _ in groups],{}
    for e in forward:
        i,j,_ = edges[e]
        a,b = layer[i],layer[mate[j]]
        if (a,b) not in steps:
            out[a].append(b)
            inc[b].append(a)
            steps[a,b]=[]
        steps[a,b].append(e)
    if any(not x for x in out+inc):
        return None
    junctions = [v for v in range(len(groups)) if len(out[v])!=1 or len(inc[v])!=1] or [0]
    links = []
    used = set()
    roots = set(junctions)
    for v in junctions:
        for a in out[v]:
            path = [v,a]
            while path[-1] not in roots:
                j = path[-1]
                if j in used:
                    return None
                used.add(j)
                path.append(out[j][0])
            if len(path) < m+3:
                return None
            links.append(path)
    if len(used)+len(junctions)!=len(groups):
        return None
    if not all(_step_ok(m,edges,ids) for ids in steps.values()):
        return None
    return PortGraph(n,edges,m,diagonal,groups,steps,junctions,links)


def identifications(n, edges, width=None):
    edges = list(edges)
    if n<=0 or any(not (0<=i<n and 0<=j<n and isinstance(w,int)) for i,j,w in edges):
        raise ValueError("invalid graph")
    for m in ([width] if width is not None else range(2,n+1)):
        if m<2:
            raise ValueError("width must be at least two")
        desc = _identify(n,edges,m)
        if desc is not None:
            yield desc
