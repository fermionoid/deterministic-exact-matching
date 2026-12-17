"""Section 98. General binary modules with k external rows.

solve(n,edges,rows,blocks) -> dict mapping each cost to original edge IDs.
A block is (ordinary_vertices, special_vertices). Only ordinary-special and
row-special edges are local blue edges; all other blue edges are external.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product, permutations
if __package__:
    from .unweighted import maximum
    from .exposure_network import rank
else:
    from unweighted import maximum
    from exposure_network import rank


def _subsets(A):
    A = tuple(sorted(A))
    for s in range(len(A)+1):
        for I in combinations(A,s):
            yield frozenset(I)


def _partitions(rows):
    if not rows:
        yield ()
        return
    for tail in _partitions(rows[1:]):
        for j in range(len(tail)):
            yield tail[:j]+(tail[j]|{rows[0]},)+tail[j+1:]
        yield (frozenset([rows[0]]),)+tail


def _classes(m,h):
    if not h:
        yield ()
        return
    if h>m:
        return
    # It suffices to separate h actual nonempty blocks.
    L = 4*h*h*(m+1).bit_length()+4
    for mod in range(h,min(m,L)+1):
        colors = [tuple(range(i,m,mod)) for i in range(mod)]
        yield from permutations(colors,h)


def _trees(R):
    """Abstract trees on positions 0,1,...,r, edges labeled by R."""
    d = len(R)+1
    for edges in combinations(combinations(range(d),2),d-1):
        comp = list(range(d))
        for a,b in edges:
            if comp[a]==comp[b]:
                break
            comp = [comp[a] if x==comp[b] else x for x in comp]
        else:
            yield from permutations(edges)


def _checks(R,tree):
    """Basis checks, universal alternatives, and a subset of transferable pairs."""
    s = len(R)-1
    checks,pairs,D = [],[[],[]],set()
    for J in _subsets(R):
        comp = list(range(s+2))
        for t,(a,b) in zip(R,tree):
            if t not in J:
                comp = [comp[a] if x==comp[b] else x for x in comp]
        def roots(X):
            return len(X)==len(J)+1 and len({comp[x] for x in X})==len(X)
        if len(R)-len(J)==2 and roots(tuple(range(2,s+2))):
            D.add(frozenset(R)-J)
        unused = tuple(~x for x in R if x not in J)
        for count in (len(J)-1,len(J)):
            if not 0<=count<=s:
                continue
            for X in combinations(range(2,s+2),count):
                if roots(X+(0,1)):
                    checks.append(X+(0,1)+unused)
                for p in range(2):
                    if roots(X+(p,)):
                        pairs[p].append(X+unused)
                        checks.append(X+unused)
                        checks.append(X+(p,)+unused)
    return sorted(set(checks)),list(product(*pairs)),frozenset(D)


def _physical_tree(O,T,R,S,ends,local_edges,E):
    """Rado transversal by direct search, used only for small modules."""
    used = {}
    adj = {t:set() for t in T}
    for t in T:
        for v in O:
            if (t,v) in local_edges:
                adj[t].add(v)
    for i in ends:
        u,v,c = E[i]
        if not c:
            if u not in T:
                u,v = v,u
            used[u] = v
    ab = next(E[i][:2] for i in ends if E[i][2])
    B = ab+tuple(S)
    # Choose the edges matched to ordinary vertices first.
    labels = sorted(T,key=lambda t:(used[t] in R,t))
    def find(j,group,tree):
        if j==len(labels):
            index = {group[v]:i for i,v in enumerate(B)}
            return tuple(tuple(sorted((index[group[x]],index[group[y]])))
                         for x,y in (tree[row] for row in R))
        t = labels[j]
        who = used[t]
        for x,y in combinations(sorted(adj[t]),2):
            if who in O and who not in (x,y):
                continue
            if group[x]==group[y]:
                continue
            if who in O:
                merged = {v:group[x] if a==group[y] else a for v,a in group.items()}
                result = find(j+1,merged,tree)
            else:
                # At this stage the uncontracted components are fixed.
                old = {group[v]:group[v] for v in B}
                for a,b in list(tree.values())+[(x,y)]:
                    q,l = old[group[a]],old[group[b]]
                    if q==l:
                        break
                    old = {v:q if m==l else m for v,m in old.items()}
                else:
                    tree[who] = (x,y)
                    result = find(j+1,group,tree)
                    del tree[who]
                    if result is not None:
                        return result
                continue
            if result is not None:
                return result
        return None
    ans = find(0,{v:v for v in O},{})
    if ans is None:
        raise AssertionError("no rooted spanning tree")
    return ans


def solve(n,edges,rows,blocks,stats=None,*,small_limit=None):
    E = tuple(edges)
    Rall = frozenset(rows)
    O,T = [],[]
    special = {}
    ordinary = {}
    taken = set(Rall)
    for j,(A,B) in enumerate(blocks):
        A,B = frozenset(A),frozenset(B)
        if len(A)!=len(B)+1 or taken.intersection(A|B) or A&B:
            raise ValueError("expected disjoint modules with one more ordinary vertex")
        taken.update(A|B)
        O.append(A)
        T.append(B)
        ordinary.update((v,j) for v in A)
        special.update((v,j) for v in B)
    if not taken<=set(range(n)):
        raise ValueError("bad vertex ID")
    N = len(O)
    outside = set(range(n))-taken
    inner = [[] for _ in O]
    red = [set() for _ in O]
    adj = [defaultdict(set) for _ in O]
    local_edges = [set() for _ in O]
    exterior = []
    for e,(u,v,c) in enumerate(E):
        if not (0<=u<n and 0<=v<n) or c not in (0,1):
            raise ValueError("expected a 0/1 edge on 0..n-1")
        if u==v:
            continue
        if c:
            if u not in ordinary or ordinary[u]!=ordinary.get(v):
                raise ValueError("red edge outside a module")
            i = ordinary[u]
            red[i].add(tuple(sorted((u,v))))
        elif u in special or v in special:
            if u not in special:
                u,v = v,u
            i = special[u]
            if v not in Rall and ordinary.get(v)!=i:
                raise ValueError("special vertex with invalid neighbor")
            adj[i][u].add(v)
            local_edges[i].add((u,v))
        else:
            if u in Rall or v in Rall:
                raise ValueError("rows must go to special vertices")
            exterior.append(e)
            continue
        inner[i].append(e)
    if stats is None:
        stats = Counter()

    @lru_cache(None)
    def hit(i,J,S):
        # Every local PM with these boundary conditions has the same cost.
        V = (O[i]-S)|T[i]|J
        if len(V)%2:
            return None
        index = {v:j for j,v in enumerate(sorted(V))}
        ids = [e for e in inner[i] if E[e][0] in V and E[e][1] in V]
        M = maximum(len(V),[(index[E[e][0]],index[E[e][1]]) for e in ids])
        if 2*len(M)==len(V):
            return tuple(ids[j] for j in M)
        return None

    empty = frozenset()
    for i in range(N):
        for o in O[i]:
            if hit(i,empty,frozenset([o])) is None:
                raise ValueError("not every ordinary singleton is exposable")
    if n%2:
        return {}

    @lru_cache(None)
    def bad(i,D):
        return frozenset(o for o in O[i] if all(
            hit(i,J,frozenset([o])) is None for J in D))

    @lru_cache(None)
    def choices(i,G,m):
        # Signature -> list of menus. One menu gives the independently
        # selectable ordinary positions S. Type alignment is via signature.
        R = tuple(sorted(G))
        r = len(R)
        s = 1+r-2*m
        bags = defaultdict(list)
        if not red[i] or s<0 or any(not any(x in adj[i][t] for t in T[i]) for x in R):
            return {}
        if len(O[i])<=((r+2)**2 if small_limit is None else small_limit):
            for S in combinations(sorted(O[i]),s):
                pm = hit(i,G,frozenset(S))
                if pm is None:
                    continue
                if m==1:
                    tree = _physical_tree(O[i],T[i],R,S,pm,local_edges[i],E)
                    D = _checks(R,tree)[2]
                else:
                    D = frozenset(J for J in map(frozenset,combinations(R,2))
                                  if hit(i,G-J,frozenset(S)) is not None)
                    tree = None
                    assert not bad(i,D)
                bags[tree,D].append(tuple(frozenset([o]) for o in S))
            return dict(bags)

        # Large-module branch: no enumeration of tuples of actual ordinary points.
        if __package__:
            from .flat_menu import menus
        else:
            from flat_menu import menus
        root = min(O[i])
        covered = hit(i,empty,frozenset([root]))
        rules = {}
        for e in covered:
            t,v = E[e][:2]
            if t not in T[i]:
                t,v = v,t
            rules[v] = tuple(sorted((adj[i][t]-{v}) & (O[i]|G)))
        src = tuple(sorted(G|{root}))
        def red_ok(X,Y):
            return any((a in X and b in Y) or (a in Y and b in X) for a,b in red[i])
        if m==1:
            for tree in _trees(R):
                tests,alts,D = _checks(R,tree)
                H = set(O[i]|G)
                for J in D:
                    for a,b in red[i]:
                        W = (G-J)|{a,b}
                        if rank(src,rules,W)==len(W):
                            H.intersection_update(v for v in list(H) if
                                rank(src,rules,W|{v})==len(W))
                assert H & O[i]==bad(i,D)
                for B in menus(src,rules,O[i],[O[i]]*(r+1),tests,H,alts):
                    if red_ok(B[0],B[1]):
                        bags[tree,D].append(B[2:])
        else:
            # For the unique module with empty bad set we only need an all-row
            # basis with m red pairs. No record of D is needed for that basis.
            for B in menus(src,rules,O[i],[O[i]]*(r+1),[tuple(range(r+1))],set(),[]):
                if all(red_ok(B[j],B[j+1]) for j in range(0,2*m,2)):
                    bags[None,None].append(B[2*m:])
        return dict(bags)

    def variants(group,G,m):
        if m==0:
            yield ('blue',group,None)
        elif len(G)==1:
            eligible = tuple(i for i in group if hit(i,G,empty) is not None)
            if eligible:
                yield ('one',eligible,None)
        elif len(G)==2:
            families = defaultdict(dict)
            for i in group:
                B = frozenset(o for o in O[i] if hit(i,G,frozenset([o])) is not None)
                if B:
                    A = frozenset(x for x in G if hit(i,frozenset([x]),empty) is not None)
                    families[A][i] = B
            for table in families.values():
                yield ('pair',tuple(table),table)
        elif m==1:
            by_type = defaultdict(dict)
            for i in group:
                for (tree,D),parts in choices(i,G,m).items():
                    for j,B in enumerate(parts):
                        by_type[tree,D,j][i] = (bad(i,D),B)
            for table in by_type.values():
                yield ('tree',tuple(table),table)
        else:
            if not any(red[i] for i in group):
                return
            # m >= 2. Decide eligible module identities before selecting positions.
            pairs = [frozenset(x) for x in combinations(sorted(G),2)]
            possible = set()
            for D in _subsets(pairs):
                ids = [i for i in group if not bad(i,D)]
                if len(ids)==1:
                    possible.add(ids[0])
            for i in sorted(possible):
                for menus_i in choices(i,G,m).values():
                    for B in menus_i:
                        yield ('multi',(i,),B)

    def restore(group,G,external):
        # Assign the rows by subset DP. Values store original edge IDs.
        state = {empty:((),0)}
        for i in group:
            S = frozenset(external[i])
            nxt = {}
            for used,(edges0,count) in state.items():
                for J in _subsets(G-used):
                    if len(J)+1<len(S) or (len(J)+1-len(S))%2:
                        continue
                    M = hit(i,J,S)
                    if M is not None:
                        nxt[used|J] = edges0+M,count+int(bool(J))
            state = nxt
        return state.get(G)

    def branch(parts,fees,items):
        loc = {}
        F,labels = [],[]
        size = 0
        def slot(domain=()):
            nonlocal size
            for v in domain:
                assert v not in loc
                loc[v] = size
            size += 1
            return size-1
        def link(u,v,e=None):
            if u!=v:
                F.append((u,v))
                labels.append(e)
        active = set()
        for G,(mode,ids,data) in zip(parts,items):
            active.update(ids)
            if mode=='blue':
                for v in sorted(G):
                    slot([v])
                for i in ids:
                    for v in sorted(O[i]|T[i]):
                        slot([v])
                    for t in sorted(T[i]):
                        for u in sorted(adj[i][t] & (O[i]|G)):
                            link(loc[t],loc[u])
            elif mode=='one':
                d = slot()
                for i in ids:
                    link(d,slot(O[i]))
            elif mode=='pair':
                d,f = slot(),slot()
                for i in ids:
                    a,x,b = slot(O[i]-data[i]),slot(),slot(data[i])
                    link(a,x)
                    link(x,b)
                    link(d,a)
                    link(f,x)
            elif mode=='tree':
                d = slot()
                for i in ids:
                    link(d,slot(data[i][0]))
                for j in range(len(G)-1):
                    slot(v for i in ids for v in data[i][1][j])
            else:
                for B in data:
                    slot(B)
        for i in range(N):
            if i not in active:
                slot(O[i])
        for v in sorted(outside):
            slot([v])
        for e in exterior:
            u,v,_ = E[e]
            if u in loc and v in loc:
                link(loc[u],loc[v],e)
        if size%2:
            return
        PM = maximum(size,F)
        if len(PM)*2!=size:
            return
        actual = tuple(labels[j] for j in PM if labels[j] is not None)
        external = [set() for i in range(N)]
        for e in actual:
            for v in E[e][:2]:
                if v in ordinary:
                    external[ordinary[v]].add(v)
        for G,(mode,ids,data) in zip(parts,items):
            restored = restore(ids,G,external)
            if restored is None:
                raise AssertionError(("failed row allocation",mode,ids,G,external,data))
            M,count = restored
            actual += M
            if count>1 and mode in ('pair','tree'):
                stats['split '+mode] += 1
            stats['success '+mode] += 1
        for i in range(N):
            if i not in active:
                actual += hit(i,empty,frozenset(external[i]))
        assert len(actual)*2==n and sorted(x for e in actual for x in E[e][:2])==list(range(n))
        assert sum(E[e][2] for e in actual)==sum(fees)
        return actual

    out = {}
    for parts in _partitions(tuple(sorted(Rall))):
        for groups in _classes(N,len(parts)):
            for fees in product(*(range((len(G)+1)//2+1) for G in parts)):
                cost = sum(fees)
                if cost in out:
                    continue
                for items in product(*(variants(C,G,m) for C,G,m in zip(groups,parts,fees))):
                    stats['branches'] += 1
                    result = branch(parts,fees,items)
                    if result is not None:
                        out[cost] = result
                        break
    return out
