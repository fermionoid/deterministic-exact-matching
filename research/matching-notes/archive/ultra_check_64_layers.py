"""Independent branch and whole-table audit. All money in integer units.
For testing, grid spacing and sampling unit can be chosen independently.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from math import ceil

stats = Counter()


def pm(vertices, edges, endpoints):
    if not vertices:
        yield frozenset()
        return
    first = min(vertices)
    for e in sorted(edges):
        pair = endpoints[e]
        if first in pair and pair <= vertices:
            for m in pm(vertices - pair, edges, endpoints):
                yield m | {e}


def components(v, ed, pts):
    while v:
        u = {min(v)}
        while True:
            a = u.union(*(pts[e] for e in ed if u & pts[e]))
            if u == a:
                break
            u = a
        v = v - u
        yield frozenset(u)


def laminar(sets):
    return all(a<=b or b<=a or not a&b for a,b in combinations(sets,2))


def owned(x, parent, family):
    return [u for u in family if parent[u] == x]


def tree(u, family):
    return {a:min((b for b in list(family)+[u] if a<b), key=len) for a in family}


def restrict(z, u):
    r = Counter()
    for t,h in z.items():
        if len(t&u)%2:
            r[t&u] += h
    return r


def case(V, pts, z, a, sl, old, spacing, unit):
    E = frozenset(range(len(pts)))
    def cross(e,t):
        return len(pts[e] & t) == 1
    w = [sl[e]+sum(a[i] for i in pts[e])+sum(p for t,p in z.items() if cross(e,t))
         for e in range(len(pts))]
    def cost(q):
        return sum(w[e] for e in q)
    allq = list(pm(V,E,pts))
    assert allq and laminar(z) and laminar(old)
    assert all(len(t)%2 and t<V for t in list(z)+list(old))
    m = max(map(abs,w)) + sum(old.values()) + 1
    olda = [-m] * len(V)
    def base(u,y,h):
        return sum(y[i] for i in u)+sum(h.values())
    A, Aold = base(V,a,z),base(V,olda,old)
    bound = -A-Aold
    assert all(0<=cost(q)-A<=bound for q in allq)
    stats['graphs'] += 1
    stats['PM'] += len(allq)
    def compress(tab, truth):
        rows = sorted(tab)
        out = {}
        i = 0
        while i<len(rows):
            out[rows[i]] = tab[rows[i]]
            j = i
            while j+1<len(rows) and rows[j+1]-rows[i]<=unit:
                j += 1
            i = max(i+1,j)
        assert out and set(out) <= truth and min(out)==min(truth) and max(out)==max(truth)
        seq = sorted(out)
        for x,y in zip(seq,seq[1:]):
            if y-x>unit:
                assert not any(x<r<y for r in truth)
        stats['compressed'] += len(out)<len(tab)
        return out

    def process(U,Q,Uedges,marked):
        # No uncleaned edge enters this routine. Q is a brute-force oracle.
        I = {u&U for u in marked if u&U and not U<=u}
        assert all(len(u)%2 for u in I) and laminar(I)
        up = tree(U,I)
        h = restrict(z,U)
        oldprice = restrict(old,U)
        here, there = base(U,a,h),base(U,olda,oldprice)
        assert all(0<=cost(q)-here<=-there-here<=bound for q in Q)
        stats['merged_marks'] += sum(1 for u in marked if u&U and not U<=u)-len(I)
        stats['complementary'] += any(U-u in I for u in I)
        tbl = {}
        for X in sorted(I,key=len)+[U]:
            kids = owned(X,up,I)
            rem = X.difference(*kids)
            bags = list(kids)+[frozenset({i}) for i in sorted(rem)]
            if X!=U:
                bags.append(U-X)
            size = len(bags)
            assert size>=2 and size%2==0
            ids = frozenset(range(size))
            home = {p:i for i,b in enumerate(bags) for p in b}
            edge = {e:frozenset(home[p] for p in pts[e]) for e in Uedges}
            local = {e for e in Uedges if len(edge[e])==2}
            # Compare the full local dual and the restriction.
            val = [sum(a[p] for p in b) for b in bags]
            price = Counter()
            for f,y in h.items():
                b = frozenset(i for i in ids if len(bags[i]&f)%2)
                assert len(b)%2
                if min(len(b),size-len(b))==1:
                    one = b if len(b)==1 else ids-b
                    val[next(iter(one))] += y
                else:
                    assert f==frozenset.union(*(bags[i] for i in b))
                    price[b] += y
            assert laminar(price) and sum(price.values()) + sum(val)==here
            for i in ids:
                dep = sum(y for t,y in price.items() if i in t)
                assert dep<=spacing,(dep,spacing,U,X,z,marked,h)
                stats['nonzero_depths'] += dep>0
            ports = [e for e in local if cross(e,X)] if X!=U else [None]
            assert ports
            for e in ports:
                ref = [q for q in Q if e is None or e in q]
                assert ref
                inside = {frozenset(j for j in q if pts[j]<=X) for q in ref}
                truth = set(map(cost,inside))
                ext = frozenset(j for j in ref[0] if not pts[j]&X)
                fixed = ext | ({e} if e is not None else set())
                assert all((r|fixed) in Q for r in inside)
                ok = {j for j in local if not cross(j,X) or j==e}
                pack = {}
                for j in ok:
                    choices = []
                    for i in edge[j]:
                        b = bags[i]
                        if b in kids:
                            choices.append(tuple(tbl[b,j].values()))
                        elif b==U-X:
                            assert j==e
                            choices.append((ext,))
                        else:
                            assert len(b)==1
                            choices.append((frozenset(),))
                    pack[j] = [p|q|{j} for p,q in product(*choices)]
                    lhs = sum(val[i] for i in edge[j])+sum(y for t,y in price.items()
                                                         if len(t&edge[j])==1)
                    for opt in pack[j]:
                        assert lhs<=cost(opt)
                        stats['package'] += 1
                tab = {}
                for loc in pm(ids,ok,edge):
                    for patches in product(*(pack[j] for j in loc)):
                        q = frozenset.union(*patches)
                        assert q in Q and fixed<=q and q-fixed in inside
                        assert sum(map(cost,patches))==cost(q)
                        tab[cost(q)-cost(fixed)] = q-fixed
                        stats['lifted'] += 1
                tbl[X,e] = compress(tab,truth)
                stats['tables'] += 1
        return tbl[U,None]

    # Enumerate offset intervals exactly. Floor differences do not iterate
    # even if an edge spans an exponential number of sampled heights.
    parent = tree(V,z)
    depth = {V:0}
    for t in sorted(z,key=len,reverse=True):
        depth[t] = depth[parent[t]] + z[t]
    res = sorted(set([F(0),F(spacing)]+[F(x)%spacing for x in depth.values()]))
    ways = Counter()
    least = {}
    recovered = set()
    full = {}
    for lo,hi in zip(res,res[1:]):
        theta = (lo+hi)/2
        def hit(t):
            return ((depth[t]-theta)//spacing -
                    (depth[parent[t]]-theta)//spacing)>0
        marked = [t for t in z if hit(t)]
        groups = defaultdict(set)
        for q in allq:
            key = tuple((t,b) for t in marked
                        if len(b:=frozenset(e for e in q if cross(e,t)))!=1)
            excess = sum(len(b)-1 for t,b in key)
            incidence = sum(len(b) for t,b in key)
            assert all(len(b)%2 and len(b)>=3 for t,b in key)
            assert 2*incidence<=3*excess
            ways[q] += (hi-lo)*excess
            least[q] = min(least.get(q,excess),excess)
            groups[key].add(q)
        for key,oracle in groups.items():
            stats['branches'] += 1
            known = frozenset().union(*(b for _,b in key))
            stats['multi_cut_id'] += len(known)<sum(len(b) for _,b in key)
            gone = frozenset().union(*(pts[e] for e in known))
            rest = V-gone
            assert len(gone)==2*len(known)
            required = {t:(len(dict(key).get(t,(0,)))-sum(cross(e,t) for e in known))
                        for t in marked}
            assert all(x==len(rest&t)%2 for t,x in required.items())
            redges = {e for e in E if pts[e]<=rest}
            prices = {e:sum(cross(e,t) for t in marked) for e in redges}
            cost_pm = {q:sum(prices[e] for e in q) for q in pm(rest,redges,pts)}
            optimum = min(cost_pm.values())
            assert optimum == sum(required.values())
            valid = {q for q,x in cost_pm.items() if x==optimum}
            assert {q|known for q in valid}==oracle
            # Stronger check: retain e iff forcing it still achieves the bound.
            edges = {e for e in redges if
                     min((x for q,x in cost_pm.items() if e in q),default=optimum+1)==optimum}
            stats['cleaned_invalid'] += any(q not in valid for q in pm(rest,edges,pts))
            stats['empty'] += not rest
            parts = list(components(rest,edges,pts))
            stats['split'] += len(parts)>1
            for t in marked:
                split = [u for u in parts if u&t and u-t]
                assert len(split)==required[t]
                assert all(len(u&t)%2 for u in split)
            total = {cost(known):known}
            for u in parts:
                block = {e for e in edges if pts[e]<=u}
                ref = {q&block for q in valid}
                proper = [t&u for t in marked if t&u and u-t]
                assert ref == {q for q in pm(u,block,pts)
                    if all(sum(cross(e,t) for e in q)==1 for t in proper)}
                bt = process(u,ref,block,marked)
                total = {x+y:r|q for x,r in total.items() for y,q in bt.items()}
            assert all(q in oracle and x==cost(q) for x,q in total.items())
            full.update(compress(total,{cost(q) for q in oracle}))
            recovered.update(oracle)
    assert recovered==set(allq)
    for q in allq:
        # Even against the single matching's excess budget, rather than D.
        assert ways[q]<=cost(q)-A and least[q]*spacing<=ways[q]
        assert least[q]<=ceil(F(bound)/spacing)
    return compress(full,set(map(cost,allq)))


def main():
    rng = Random(64003)
    def nested(v):
        # Include private prices, both complementary sides and nontrivial chains.
        t = list(v)
        rng.shuffle(t)
        z = {}
        def rec(b):
            if len(b)>1 or rng.randrange(2)==0:
                z[frozenset(b)] = rng.randrange(1,10)
            if len(b)>1:
                cut = rng.randrange(1,len(b)-1,2)
                rec(b[:cut])
                rec(b[cut:-1])
        cut = rng.randrange(1,len(t),2)
        rec(t[:cut])
        rec(t[cut:])
        return z
    # K6 with both complementary marked shores; all edges survive a clean.
    v = frozenset(range(6))
    g = list(map(frozenset,combinations(v,2)))
    h = {frozenset(range(3)):20,frozenset(range(3,6)):3}
    case(v,g,h,[0]*6,list(range(len(g))),nested(v),F(1,2*10**44*10**9),5)
    # Disjoint instances so the component product cannot be skipped.
    v=frozenset(range(12))
    g = g+[frozenset(i+6 for i in e) for e in g]
    case(v,g,h,[0]*12,list(range(len(g))),nested(v),4,9)
    for i in range(110):
        n = rng.choice([6,8,10,12,14])
        v = frozenset(range(n))
        edges = [frozenset({j,j+1}) for j in range(0,n,2)]
        extra = rng.sample(list(combinations(range(n),2)),n+2)
        edges.extend(map(frozenset,extra))
        shares = nested(v)
        if i%9==0:
            shares = {frozenset(range(j)):rng.randint(1,4) for j in range(1,n,2)}
        a = [rng.randint(-200,200) for _ in v]
        sl = [rng.randint(0,11) for _ in edges]
        case(v,edges,shares,a,sl,nested(v),rng.choice([4,7,11,19]),rng.choice([4,20,50]))
    print(dict(sorted(stats.items())))
    assert all(stats[k]>0 for k in ['split','complementary','nonzero_depths','merged_marks',
                                  'multi_cut_id','empty','compressed','cleaned_invalid'])


if __name__=="__main__":
    main()
