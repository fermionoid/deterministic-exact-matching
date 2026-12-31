"""Independent local tests for section 38.4. Standard library, Python 3.11+.
Enumerate the actual parent completions separately from the proxy calculation.
No implementation or data files imported. No claims of exhaustive graph search.
"""
from functools import lru_cache
from itertools import combinations, product
from collections import Counter

stats = Counter()
different = Counter()
def check(block_sizes, links, ds, special=False):
    B = set(range(len(block_sizes)))
    U, n = [], len(B)
    for h in block_sizes:
        U.append(set(range(n, n+h)))
        n += h
    V = set(range(n))
    idx = {v:i for i,vs in enumerate(U) for v in vs}
    E, w = [], []
    def add(a,b,c):
        E.append((a,b))
        w.append(c)
    def big(j):
        return (-1)**j*((1 << (75+13*j)) + j*j+3*j+5)
    for vs in U:
        vs = sorted(vs)
        if len(vs) > 1:
            for j,v in enumerate(vs):
                add(v,vs[j-1],0 if special else big(len(E)))
    if special:
        add(4,6,1)
    @lru_cache(None)
    def pm(on):
        if not on:
            return (frozenset(),)
        a = min(on)
        return tuple(M | {e} for e,(u,v) in enumerate(E)
                     if a in (u,v) and u in on and v in on
                     for M in pm(on-{u,v}))
    def cost(M):
        return sum(w[e] for e in M)
    def ends(M):
        return {x for e in M for x in E[e]}
    def spec(vs, required=frozenset()):
        return {cost(M) for M in pm(frozenset(vs)) if M >= required}
    # Identity left-right edges are present.  A link i->j is usable iff j reaches i.
    reach = [{i} for i in range(len(B))]
    for i,j,_ in links:
        reach[i].add(j)
    for k in sorted(B):
        for i in sorted(B):
            if k in reach[i]:
                reach[i] |= reach[k]
    comp = [{j for j in reach[i] if i in reach[j]} for i in sorted(B)]
    allowed = [set() for i in B]
    a = {}
    correction = {}
    for i,j,z in links:
        v = min(U[j])+z
        assert v in U[j]
        if j in comp[i]:
            allowed[j].add(v)
            a[v], = spec(U[j]-{v})
            correction[i,j] = (17*i if special else big(21+i)-big(27+j))
            add(i,v,correction[i,j]-a[v])
        else:
            add(i,v,big(len(E)))
    pm.cache_clear()
    W, = spec(V)
    adj = [set() for _ in range(n)]
    for x,y in E:
        adj[x].add(y)
        adj[y].add(x)
    gs = list(range(len(E)))
    def cross(e):
        return E[e][0] in B
    H = {e for e in gs if cross(e)}
    inner = [{e for e in gs if not cross(e) and E[e][0] in U[i]} for i in sorted(B)]
    def outside(D):
        for seq in product(*[[e for e in sorted(H) if E[e][0]==i and E[e][1] not in D]
                              for i in sorted(B-D)]):
            if len(ends(seq))==2*len(seq):
                yield set(seq)
    for d in ds:
        for dd in combinations(range(n),d):
            D = set(dd)
            b = len(D & B)
            if 2*b>d:
                continue
            full = pm(frozenset(V-D))
            for R in outside(D):
                taken = ends(R) | D
                u = [len(taken & vs) for vs in U]
                if any(x%2==0 for x in u):
                    continue
                assert sum(x-1 for x in u)==d-2*b
                for i in sorted(B):
                    if u[i]+1+2*b != d+2:
                        continue
                    K = comp[i]
                    avail = inner[i] - {e for e in inner[i] if ends([e]) & taken}
                    # All deleted left vertices must be linked to distinct internal forced edges.
                    for links0 in product(*[[(e,v) for e in sorted(avail) if adj[v]&ends([e])]
                                             for v in sorted(B&D)]):
                        L = dict(links0)
                        if len(ends(L)) != 2*b:
                            continue
                        options = [None] + [(e,v) for e in gs for v in sorted(D-B)
                                        if (e in R or not ends([e]) & taken)
                                        and not ends([e])&ends(L) and adj[v]&ends([e])]
                        for extra in options:
                            F = dict(L)
                            if extra is not None:
                                F[extra[0]]=extra[1]
                            needed = set(F)
                            incoming = {e for e in R if E[e][0] in K and E[e][1] in U[i]}
                            inK = {e for e in R if E[e][0] in K}
                            forced = None
                            if K & D:
                                kind = 'relink'
                                e = next(e for e in L if L[e] in K)
                                assert allowed[i]&ends([e])
                                paid = set(L)-{e}
                            else:
                                paid = set(L)
                                assert incoming
                                e = min(incoming)
                                v = E[e][1]
                                if len(incoming)>=2:
                                    kind = 'two'
                                    q = E[max(incoming)][1]
                                    assert q in allowed[i] and q not in F.values()
                                    forced = v
                                else:
                                    P = reach[i]
                                    im = sorted(idx[E[f][1]] for f in R if E[f][0] in P)
                                    assert im==sorted(P)
                                    assert all(idx[E[f][1]] in comp[E[f][0]]
                                               for f in R if E[f][0] in P)
                                    assert all(not U[j]&D and not inner[j]&needed for j in K-{i})
                                    if e in F:
                                        kind = 'self'
                                        assert F[e] in U[i] and (F[e] in allowed[i] or F[e] in adj[v])
                                        forced = v
                                    elif needed & inK:
                                        kind = 'other'
                                        h = min(needed & inK)
                                        assert F[h] in U[i] & allowed[i]
                                        forced = v
                                    else:
                                        kind = 'free'
                            free = kind=='free'
                            notpaid = (needed&inner[i])-paid
                            assert all(F[h] in U[i] & D for h in notpaid-set(L))
                            rem = U[i]-taken-ends(paid)
                            if kind=='relink':
                                assert len(U[i])+1-len(rem)==d
                                vals = spec(rem,notpaid)
                            else:
                                assert len(U[i])+1-(len(rem)+2)==d
                                rem = rem|{v}
                                vals = set()
                                for z in allowed[i]&rem:
                                    if forced is not None and z!=forced:
                                        continue
                                    vals.update(x+W-a[z] for x in spec(rem-{z},notpaid))
                                if free:
                                    off = sum(correction[j,j] for j in K)-W
                                else:
                                    off = -(W-a[v])
                                vals = {x+off for x in vals}
                            vals = {x+cost(paid)+cost(R-inK if free else R) for x in vals}
                            for j in sorted(B-{i}):
                                if not free or j not in K:
                                    vals = {x+y for x in vals for y in spec(U[j]-taken,needed&inner[j])}
                            exact, parent = set(),set()
                            for M in full:
                                if not M>=needed:
                                    continue
                                if M&H==R:
                                    exact.add(cost(M))
                                if not free:
                                    continue
                                rg = {f for f in M&H if E[f][0] in K}
                                if (M&H)-rg == R-inK and sorted(idx[E[f][1]] for f in rg)==sorted(K):
                                    parent.add(cost(M))
                            if not free:
                                parent = exact
                            assert vals==parent and exact<=vals, (E,D,R,F,kind,vals,exact,parent)
                            stats[kind]+=1
                            if exact and exact!=vals:
                                different[kind]+=1
                                if special and D=={3,5} and not F:
                                    print('restricted vs free',sorted(exact),sorted(vals))
    pm.cache_clear()

def test():
    check((5,1),[(0,0,0),(0,0,2),(1,1,0)], [2],True)
    for b in (2,3):
        for h in (3,5,7):
            for strong in (False,True):
                links = [(j,j,0) for j in range(b)]
                links += [(0,0,z) for z in range(1,h)] + [(0,0,1)]
                links += [(1,0,z) for z in range(h)]
                if strong:
                    links.append((0,1,0))
                if b==3:
                    links.extend([(2,0,1),(2,0,h-1),(2,1,0)])
                check([h]+[1]*(b-1),links,[2,4])
    print('proxy branches',stats,'different with nonempty restricted',different)
    assert set(stats)=={'self','other','free','relink','two'}
if __name__=='__main__':
    test()
