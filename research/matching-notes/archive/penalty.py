"""Sections 99-100. Exact matching with parameter max_M(red(M)-unmatched(M)).

Input: n, sequence of undirected (u,v,0/1), vertex names 0..n-1.
Output: attainable cost -> matching as original edge IDs. Self-loops ignored.
NetworkX is only needed by the initial ordinary weighted matching routines.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
if __package__:
    from .unweighted import maximum
    from .exposure import Shore
    from .certified_boxes import certified_boxes
    from .hot_modules import _classes, _partitions, _subsets
    from .penalty_core import decompose
    from .penalty_local import tables
    from .penalty_mark import menus
else:
    from unweighted import maximum
    from exposure import Shore
    from certified_boxes import certified_boxes
    from hot_modules import _classes, _partitions, _subsets
    from penalty_core import decompose
    from penalty_local import tables
    from penalty_mark import menus


EMPTY = frozenset()


def _covers(slots,S):
    return len(slots)==len(S) and all(len(S.intersection(B))==1 for B in slots)


def _perfect(V,E,ids):
    index = {v:i for i,v in enumerate(sorted(V))}
    keep = [e for e in ids if E[e][0] in V and E[e][1] in V]
    M = maximum(len(V),[(index[E[e][0]],index[E[e][1]]) for e in keep])
    if len(M)*2==len(V):
        return tuple(keep[j] for j in M)
    return None


def module_spectrum(edges,blocks,balanced,rows,stats=None,limit=None):
    """Section 99. Rows are mandatory, have cost-zero edges, and no row pairs.

    Each block is (O,tuple(groups),Z). The balanced block may be empty.
    Input IDs need not be continuous. No loops. Every ordinary-ordinary edge
    within a block is treated as internal. Only cross-block edges are external.
    """
    if stats is None:
        stats = Counter()
    E = tuple(edges)
    rows = frozenset(rows)
    count = len(blocks)
    blocks = tuple(blocks)+(balanced,)
    V = [frozenset(O).union(*groups,Z) for O,groups,Z in blocks]
    special = [frozenset().union(*groups) for O,groups,Z in blocks]
    owner = {v:i for i,B in enumerate(V) for v in B}
    inner = [[] for B in blocks]
    port = [defaultdict(list) for B in blocks]
    exterior = []
    for e,(u,v,c) in enumerate(E):
        if v in rows:
            u,v = v,u
        if u in rows:
            assert not c and v not in rows
            i = owner[v]
            port[i][u,v in special[i]].append(e)
        elif owner[u]!=owner[v]:
            assert not c and u in blocks[owner[u]][0] and v in blocks[owner[v]][0]
            exterior.append(e)
        else:
            inner[owner[u]].append(e)

    @lru_cache(None)
    def data(i,P,Q):
        ids = list(inner[i])
        for x in sorted(P|Q):
            ids.extend(port[i][x,x in P])
        return tuple(E[e] for e in ids),tuple(ids)

    @lru_cache(None)
    def available(i,P,Q):
        if any(not port[i].get((x,x in P)) for x in P|Q):
            return ()
        A,ids = data(i,P,Q)
        return tuple(tables(A,blocks[i],P,Q))

    @lru_cache(None)
    def empty_hit(i,S):
        return _perfect(V[i]-S,E,inner[i])

    @lru_cache(None)
    def local(i,P,Q,S):
        if not P and not Q:
            M = empty_hit(i,S)
            if M is None:
                return {}
            assert not sum(E[e][2] for e in M)
            return {0:M}
        _,ids = data(i,P,Q)
        ans = {}
        for c,slots,restore in available(i,P,Q):
            if c not in ans and _covers(slots,S):
                ans[c] = tuple(ids[j] for j in restore(S))
        return ans

    def restore_group(P,Q,group,cost,X):
        # All projected choices have at least one distribution. The subset
        # DP avoids reconstructing the path proof in the matching routine.
        state = {(EMPTY,0):()}
        for i in group:
            nxt = {}
            for (done,w),prev in state.items():
                for J in _subsets((P|Q)-done):
                    if (len(J)+len(X[i])+len(V[i]))%2:
                        continue
                    if len(X[i])>len(J)+1:
                        continue
                    for c,M in local(i,P&J,Q&J,X[i]).items():
                        if c+w<=cost:
                            nxt[done|J,w+c] = prev+M
            state = nxt
        return state.get((P|Q,cost))

    def located(i,P,Q,lower=0,upper=None):
        for c,S,_ in available(i,P,Q):
            if c>=lower and (upper is None or c<=upper):
                yield (c,P,Q,(i,),tuple(S),(),'located')

    @lru_cache(None)
    def signature(i,P,Q):
        # Every idle point of the donor can accept a removable pair.
        # A candidate with the same family cannot coexist in this color.
        families = []
        for o in sorted(blocks[i][0]):
            possible = set()
            for J in map(frozenset,combinations(sorted(P|Q),2)):
                for c in local(i,J&P,J&Q,frozenset([o])):
                    possible.add((J,c))
            families.append(frozenset(possible))
        return frozenset(families)

    @lru_cache(None)
    def tree_tables(i,P,Q,c):
        if not all(port[i].get((x,x in P)) for x in P|Q):
            return {}
        A,_ = data(i,P,Q)
        index = Counter()
        answer = {}
        for key,H,slots,_ in menus(A,blocks[i],P,Q,c):
            j = index[key]
            index[key] += 1
            answer[key,j] = (H,tuple(slots))
        return answer

    def positive(group,P,Q):
        G = P|Q
        r = len(G)
        if len(group)==1:
            yield from located(group[0],P,Q,1)
            return
        if r==1:
            # A used module exposes zero ordinary points when it pays.
            by_cost = defaultdict(list)
            for i in group:
                for c in local(i,P,Q,EMPTY):
                    if c:
                        by_cost[c].append(i)
            for c,ids in by_cost.items():
                nodes = (EMPTY,)+tuple(blocks[i][0] for i in ids)
                yield (c,P,Q,tuple(ids),nodes,tuple((0,j+1) for j in range(len(ids))),'one')
            return
        if r==2:
            by_type = defaultdict(dict)
            for i in group:
                active = defaultdict(set)
                for o in blocks[i][0]:
                    for c in local(i,P,Q,frozenset([o])):
                        if c:
                            active[c].add(o)
                for c,B in active.items():
                    J = frozenset(x for x in G if c in local(i,P&{x},Q&{x},EMPTY))
                    by_type[c,J][i] = frozenset(B)
            for (c,J),info in by_type.items():
                nodes,links = [EMPTY,EMPTY],[]
                for i,B in info.items():
                    j = len(nodes)
                    nodes.extend((blocks[i][0]-B,EMPTY,B))
                    links.extend(((0,j),(1,j+1),(j,j+1),(j+1,j+2)))
                yield (c,P,Q,tuple(info),tuple(nodes),tuple(links),'pair')
            return

        by_type = defaultdict(list)
        for i in group:
            by_type[signature(i,P,Q)].append(i)
        for ids in by_type.values():
            if len(ids)==1:
                yield from located(ids[0],P,Q,1)

        if len(Q)>1:
            return
        for c in range(1,3-len(Q)):
            if limit is not None and c>limit:
                continue
            aligned = defaultdict(dict)
            for i in group:
                for key,record in tree_tables(i,P,Q,c).items():
                    aligned[key][i] = record
            for info in aligned.values():
                nodes = [EMPTY]+[H for H,S in info.values()]
                links = tuple((0,j+1) for j in range(len(info)))
                for j in range(r-1):
                    nodes.append(frozenset().union(*(S[j] for H,S in info.values())))
                yield (c,P,Q,tuple(info),tuple(nodes),links,'tree')

    def variants(group,G):
        for P in _subsets(G):
            Q = G-P
            if any(not any(port[i].get((x,x in P)) for i in group) for x in G):
                continue
            # All uncharged assignments can be left as an ordinary graph.
            vertices = G.union(*(V[i] for i in group))
            names = sorted(vertices)
            index = {v:j for j,v in enumerate(names)}
            links = [(index[a],index[b]) for i in group for a,b,c in data(i,P,Q)[0]
                     if c==0]
            yield (0,P,Q,group,tuple(frozenset([v]) for v in names),tuple(links),'free')
            if limit!=0:
                yield from positive(group,P,Q)

    def project(items):
        loc,nodes,links,record,active = {},[],[],[],set()
        for c,P,Q,ids,slots,aux,name in items:
            active.update(ids)
            shift = len(nodes)
            for j,A in enumerate(slots):
                for v in A:
                    if v in loc:
                        raise AssertionError("overlapping position domains")
                    loc[v] = shift+j
            nodes.extend(slots)
            links.extend((shift+a,shift+b) for a,b in aux)
            record.extend([None]*len(aux))
        for i in range(count):
            if i not in active:
                for v in blocks[i][0]:
                    loc[v] = len(nodes)
                nodes.append(blocks[i][0])
        if len(nodes)%2:
            return None
        for e in exterior:
            u,v,_ = E[e]
            if u in loc and v in loc and loc[u]!=loc[v]:
                links.append((loc[u],loc[v]))
                record.append(e)
        PM = maximum(len(nodes),links)
        if 2*len(PM)!=len(nodes):
            return None
        M = tuple(record[j] for j in PM if record[j] is not None)
        X = [set() for _ in blocks]
        for e in M:
            for x in E[e][:2]:
                X[owner[x]].add(x)
        X = list(map(frozenset,X))
        for c,P,Q,ids,slots,aux,name in items:
            A = restore_group(P,Q,ids,c,X)
            if A is None:
                raise AssertionError(('failed lift',name,ids,P,Q,c,X))
            M += A
            stats['lift '+name] += 1
        for i in range(count):
            if i not in active:
                M += local(i,EMPTY,EMPTY,X[i])[0]
        assert sorted(v for e in M for v in E[e][:2])==sorted(rows|set(owner))
        return M

    answer = {}
    for J in _subsets(rows):
        for P in _subsets(J):
            table = tuple(located(count,P,J-P))
            if not table:
                continue
            for parts in _partitions(tuple(sorted(rows-J))):
                for colors in _classes(count,len(parts)):
                    for items in product(table,*(variants(C,G) for C,G in zip(colors,parts))):
                        cost = sum(item[0] for item in items)
                        if cost in answer or limit is not None and cost>limit:
                            continue
                        stats['module branches'] += 1
                        M = project(items)
                        if M is not None:
                            assert sum(E[e][2] for e in M)==cost
                            answer[cost] = M
    return answer


def _pairs(rows,edges,can_leave):
    """Select disjoint row pairs or leave rows for the blocks."""
    if not rows:
        yield (),EMPTY
        return
    x = min(rows)
    if x in can_leave:
        for M,P in _pairs(rows-{x},edges,can_leave):
            yield M,P|{x}
    for y in sorted(rows-{x}):
        for e in edges.get((x,y),{}).values():
            for M,P in _pairs(rows-{x,y},edges,can_leave):
                yield (e,)+M,P


def _top_boxes(shore):
    if shore.d<0:
        return
    if not shore.edges:
        yield tuple(frozenset([v]) for v in sorted(shore.ports))
    elif len(shore.ports)<=min(12,shore.d+4):
        for S in _subsets(shore.ports):
            if len(S)<=shore.d and shore.complete(S) is not None:
                yield tuple(frozenset([v]) for v in sorted(S))
    else:
        yield from certified_boxes(shore)


def decide(n,edges,r):
    """True iff an original perfect matching uses exactly r red edges."""
    if not isinstance(r,int):
        raise ValueError("expected an integer target")
    if n%2 or r<0 or 2*r>n:
        return False
    E = tuple(edges)
    if 2*len(E)<n:
        return False
    kernel = decompose(n,E)
    if kernel is None or r>kernel['K']:
        return False
    return r in solve(n,E,kernel=kernel)


def solve(n,edges,stats=None,*,kernel=None):
    """Compute the full spectrum. Every accepted entry is lifted and verified."""
    E = tuple(edges)
    if stats is None:
        stats = Counter()
    if 2*len(E)<n:
        return {}
    D = decompose(n,E) if kernel is None else kernel
    if D is None:
        return {}
    U,A = frozenset(D['U']),frozenset(D['high'])
    C = frozenset().union(*D['pure'])
    blocks = D['blocks']
    balance = D['balanced']
    K = D['K']
    stats.update({'kappa':K,'removed':len(U),'high':len(A),'pure':len(D['pure'])})
    result = {}
    zone = A|U|C
    order = sorted(zone)
    index = {v:i for i,v in enumerate(order)}
    for pay in _subsets(U):
        if len(pay)>K:
            continue
        kept,H,origin = [],[],[]
        for e,(u,v,c) in enumerate(E):
            if u==v:
                continue
            if u in U or v in U:
                payer = min({u,v}&U)
                if any((x in pay)!=(c==1 and x==payer) for x in {u,v}&U):
                    continue
                c = 0
            if u in C or v in C:
                assert u in zone and v in zone and c==0
                H.append((index[u],index[v]))
                origin.append(e)
            else:
                kept.append((u,v,c,e))
        shore = Shore(len(order),H,[index[v] for v in A|U])
        for B in _top_boxes(shore):
            stats['top boxes'] += 1
            loc = {order[x]:min(order[j] for j in group) for group in B for x in group}
            rows = frozenset(loc.values())
            pairs = defaultdict(dict)
            F = []
            for u,v,c,e in kept:
                if u in zone and u not in loc or v in zone and v not in loc:
                    continue
                x,y = loc.get(u,u),loc.get(v,v)
                if x==y:
                    continue
                if x in rows and y in rows:
                    pairs[min(x,y),max(x,y)].setdefault(c,e)
                else:
                    F.append((x,y,c,e))
            supported = (set(),set())
            for u,v,c,e in F:
                supported[c].update({u,v}&rows)
            for M0,R in _pairs(rows,pairs,supported[0]|supported[1]):
                subtotal = len(pay)+sum(E[e][2] for e in M0 if not set(E[e][:2])&U)
                if subtotal>K:
                    continue
                for choice in _subsets(R & supported[0] & supported[1]):
                    charged = choice | (R - supported[0])
                    start = subtotal+len(charged)
                    if start>K:
                        continue
                    inputs,ids,reachable = [],[],set()
                    for u,v,c,e in F:
                        S = {u,v}&rows
                        if S:
                            x = next(iter(S))
                            if x not in R or c!=int(x in charged):
                                continue
                            reachable.add(x)
                            c = 0
                        inputs.append((u,v,c))
                        ids.append(e)
                    if reachable!=R:
                        continue
                    tail = module_spectrum(inputs,blocks,balance,R,stats,K-start)
                    for fee,M1 in tail.items():
                        cost = start+fee
                        if cost in result:
                            continue
                        M = M0+tuple(ids[j] for j in M1)
                        exposed = frozenset(index[v] for e in M for v in E[e][:2] if v in zone)
                        top = shore.complete(exposed)
                        assert top is not None
                        M += tuple(origin[j] for j in top)
                        assert sorted(v for e in M for v in E[e][:2])==list(range(n))
                        assert sum(E[e][2] for e in M)==cost
                        result[cost] = M
                        if len(result)==K+1:
                            return result
    return result
