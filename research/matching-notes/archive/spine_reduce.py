"""Section 105. Dual-tree reduction for bicritical graphs with nonnegative costs.

The local oracle solves an induced subgraph with bounded penalty parameter.
No claim about the oracle's execution time is needed to run the reduction.
All coordinates are in doubled units; sample positions use quadrupled units.
"""
from collections import Counter,defaultdict
from itertools import combinations
from functools import lru_cache
if __package__:
    from .price_forest import peel
    from .red_chain import spectrum
    from .unweighted import maximum
else:
    from price_forest import peel
    from red_chain import spectrum
    from unweighted import maximum


def _axis(T,y):
    pos = {}
    # A stop record is active exactly when no ancestor stopped already.
    stops = []
    def visit(C,a,d,h):
        if len(C.V)==1:
            v, = C.V
            pos[v] = (a,d,h)
            return
        if y in C.V:
            assert not d and not h
            for B in C.kids:
                visit(B,a+C.z,0,0)
        else:
            bound = -C.h-d
            if bound>h:
                stops.append((a,h,bound))
            for B in C.kids:
                visit(B,a,d+C.z,max(h,bound))
    for C in T.roots:
        visit(C,0,0,0)
    return pos,stops


def _states(T,y):
    pos,stops = _axis(T,y)
    D = pos[y][0]
    k = T.k
    bad = 0
    for s in range(2*k,D-2*k):
        t = 2*s+1
        P,A,B = set(),set(),set()
        neg = sum(2*lo<=abs(2*a-t)<2*hi for a,lo,hi in stops)
        for v,(a,d,h) in pos.items():
            length = abs(2*a-t)
            if length<2*h:
                continue
            if length+2*d<2*T.r[v]:
                P.add(v)
            elif length+2*d<-2*T.r[v]:
                neg += 1
            elif 2*a<t:
                A.add(v)
            else:
                B.add(v)
        assert A and B and len(P)>=neg+2
        if len(P)!=neg+2:
            bad += 1
            continue
        assert not len(A)%2 and not len(B)%2
        yield t,(frozenset(A),frozenset(B),frozenset(P))
    assert bad<=4*k


def _chain(T,y):
    D = sum(z for F,z in T.Z.items() if y in F)
    last = None
    cuts = []
    for t,state in _states(T,y):
        if last is not None and t-last<4*T.k:
            continue
        assert t-(last or 0)<=16*T.k
        if cuts:
            assert len(T.V-state[0]-cuts[-1][1])<=1
        cuts.append(state)
        last = t
    assert 2*D-(last or 0)<=16*T.k
    return cuts


def _far(T,red):
    # Distance to H is the sum of branch lengths with no red endpoint.
    y = max(sorted(T.V),key=lambda v:sum(z for F,z in T.Z.items() if v in F and not red&F))
    D = sum(z for F,z in T.Z.items() if y in F)
    h = sum(z for F,z in T.Z.items() if y in F and not red&F)
    if h<=24*T.k:
        return None
    for t,(A,B,P) in _states(T,y):
        if 2*D-32*T.k<t<2*D-16*T.k:
            assert not red&B
            return B,P
    raise AssertionError("no good threshold on a long twig")


def _contract(T,E,B,P,query):
    outside = sorted(T.V-B)
    new = {v:i for i,v in enumerate(outside)}
    edge = {}
    touch = defaultdict(list)
    base = tuple(i for i in T.W if E[i][0] in B)
    assert len(base)*2==len(B)
    assert all(E[i][1] in B and not E[i][2] for i in base)
    for i,(u,v,c) in enumerate(E):
        if u in B and v in B:
            continue
        if v in B:
            u,v = v,u
        if u in B:
            assert v in P
            touch[u].append((v,c,i))
        else:
            edge[min(new[u],new[v]),max(new[u],new[v]),c] = ((i,),False)
    for u,v in combinations(sorted(touch),2):
        table = query(B-{u,v},18*T.k)
        for p,a,i in touch[u]:
            for q,b,j in touch[v]:
                if p==q:
                    continue
                for w,M in table.items():
                    assert a+b+w<=T.k
                    e = min(new[p],new[q]),max(new[p],new[q]),a+b+w
                    edge.setdefault(e,((i,j)+tuple(M),True))
    record = tuple(edge.values())
    def lift(I):
        count = sum(record[i][1] for i in I)
        assert count<=1
        return tuple(j for i in I for j in record[i][0]) + (() if count else base)
    return len(new),tuple(edge),lift


def solve(n,edges,oracle,stats=None,select=None,inspect=None):
    """Assumes bicritical input with n>=4. The caller supplies the local solver.

    oracle(n,E,U,L,bound) returns cost -> tuple of E indices for G[U].
    select may replace a maximum PM by another one to test different spines.
    inspect may check intermediate bicritical instances for testing.
    """
    if stats is None:
        stats = Counter()
    E = tuple((u,v,c) for u,v,c in edges if u!=v)
    input_ids = tuple(i for i,(u,v,c) in enumerate(edges) if u!=v)
    history = []
    old_k = None
    while True:
        assert n>=4 and n%2==0
        V = frozenset(range(n))
        T = peel(V,E,n*(1+max(c for u,v,c in E)),True)
        k = T.k
        assert old_k is None or k==old_k
        old_k = k
        if inspect:
            inspect(n,E,T)
        if not k:
            out = {0:T.W}
            break
        assert min(T.r.values())>=-k and max(T.r.values())<=2*k
        W = T.W if not select else tuple(select(n,E,T))
        assert sum(E[i][2] for i in W)==k
        assert sorted(v for i in W for v in E[i][:2])==list(range(n))
        T.W = W
        red = frozenset(v for i in W if E[i][2] for v in E[i][:2])

        @lru_cache(None)
        def has(U):
            if len(U)%2:
                return False
            if not U:
                return True
            return len(U)==2*len(maximum(n,[(u,v) for u,v,c in E if u in U and v in U]))

        def query(U,bound):
            if not U:
                return {0:()}
            if not has(U):
                return {}
            stats['queries'] += 1
            stats['twig queries'] += int(bound>k)
            return oracle(n,E,U,40*k,bound)

        far = _far(T,red)
        if far:
            n,E,lift = _contract(T,E,*far,query)
            stats['rounds'] += 1
            history.append(lift)
            continue
        chains = [_chain(T,y) for y in sorted(red)]
        stats['cuts'] += sum(map(len,chains))
        chains = [C for C in chains if C]
        stats['axes'] += len(chains)
        @lru_cache(None)
        def rec(j,U):
            if not U:
                return {0:()}
            if not has(U) or not has(V-U):
                return {}
            if j==len(chains):
                return query(U,k)
            return spectrum(n,chains[j],lambda X:rec(j+1,X),U)
        out = rec(0,V)
        break
    for lift in reversed(history):
        out = {w:lift(I) for w,I in out.items()}
    return {w:tuple(input_ids[i] for i in I) for w,I in out.items()}
