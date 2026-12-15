"""Independent finite checks of the constrained matching decomposition. No solver imports."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from random import Random

R = Random(228)
C = Counter()
pc = int.bit_count


def bits(s):
    while s:
        v = s & -s
        s ^= v
        yield v


def crossing(e, s):
    return pc(e[0] & s) == 1


def internal(M, s):
    return tuple(sorted(e for e in M if not e[0] & ~s))


def tree(vs):
    units = list(bits(vs))
    R.shuffle(units)
    out = set()
    while len(units) >= 3:
        if len(units) == 4 and R.randrange(2):
            break
        if R.randrange(2):
            R.shuffle(units)
        t = sum(units[:3])
        units = [t] + units[3:]
        out.add(t)
    if len(units) == 4 and R.randrange(2):
        out.add(sum(units[1:]))
    for v in bits(vs):
        if not R.randrange(10):
            out.add(v)
    return out


def parents(vs, fam):
    return {a: min((b for b in fam | {vs} if a != b and not a & ~b), key=pc) for a in fam}


def width(options, weights):
    vals = [sum(weights[e] for e in M) for M in options]
    return max(vals) - min(vals)


def components(vs, edges):
    while vs:
        u = vs & -vs
        while True:
            b = u
            for e in edges:
                if e[0] & b:
                    b |= e[0]
            if b == u:
                break
            u = b
        vs ^= u
        yield u


def fillings(V, E, cuts):
    adj = {v: [e for e in E if e[0] & v] for v in bits(V)}

    @lru_cache(None)
    def rec(t):
        if not t:
            return [()]
        v = t & -t
        return [(e,) + rest for e in adj[v] if not e[0] & ~t for rest in rec(t ^ e[0])]

    def pm(s):
        return [tuple(sorted(m)) for m in rec(s) if all(
            sum(crossing(e, f) for e in m) == pc(f & s) % 2 for f in cuts)]
    return pm


def qcheck(U, bags, interiors):
    # Create an old laminar family independently of the center cuts.
    fam = tree(U)
    if not fam:
        return
    parent = parents(U, fam)
    z = {f: R.randint(1, 30) for f in fam}
    depth = max(sum(z[f] for f in fam if f & v) for v in bits(U))
    charge = {}
    for b in bags:
        r = {f: pc(b & f) % 2 for f in fam | {U}}
        g = {f: r[f] - sum(r[k] for k in fam if parent[k] == f) for f in r}
        assert sum(g.values()) == 1
        q = {U: 0}
        for f in sorted(fam, key=pc, reverse=True):
            q[f] = q[parent[f]] + (1 - 2*r[f])*z[f]
        adj = sum(q[f]*g[f] for f in q)
        for t in q:
            q[t] -= adj
        assert sum(q[t]*g[t] for t in q) == 0
        for f in fam:
            assert (q[f] - q[parent[f]]) * (2*r[f] - 1) + z[f] == 0
            assert sum(z[k] for k in fam if not f & ~k) <= depth
        for v in bits(b):
            alpha = min((k for k in q if k & v), key=pc)
            load = {k: int(bool(k & v)) for k in q}
            # imbalance after choosing v, check flow conservation per layer
            for k in fam:
                assert r[k] - load[k] in (0, 2*r[k]-1)
                C['internal directions'] += 1
            for k in q:
                assert g[k] - (k == alpha) + sum(r[j]-load[j] for j in fam if parent[j] == k) == r[k] - load[k]
            charge[v] = q[alpha]
            assert charge[v] == sum(z[f]*abs(r[f]-load[f]) for f in fam)
    for f in fam:
        assert sum(pc(b & f) % 2 for b in bags) % 2 == 1
    for b, e in interiors:
        v = b & e[0]
        for M in interiors[b, e]:
            assert sum(z[f] * sum(crossing(a, f) for a in M) for f in fam) >= charge[v]
            C['old sign packages'] += 1
    if any(f & b and f & ~b and b & ~f for f in fam for b in bags):
        C['crossed trees'] += 1


def case(n, dense, tight=False):
    V = (1 << n) - 1
    E = [(i+j, 0) for i, j in combinations(bits(V), 2) if dense or R.random() < .47]
    E.extend((e[0], 1) for e in E[:] if R.random() < .08)
    allpm = fillings(V, E, set())(V)
    if not allpm:
        return
    M = R.choice(allpm)
    gain = {e: R.randint(-8, 8) for e in E}
    origin = tree(V)
    if tight:
        # A first marker at a shore of size five in dense graphs.
        e = list(M)
        R.shuffle(e)
        pair = [a[0] for a in e]
        port = next(bits(pair[2]))
        f = pair[0] | pair[1] | port
        origin = {f}
        if R.randrange(2):
            origin.add(V ^ f)
        if R.randrange(2):
            origin.add(pair[0] | port)
        if R.randrange(2):
            origin.add(pair[3] | (pair[2] ^ port))

    z = {a: R.randint(1, 8) for a in origin}
    par = parents(V, origin)
    depth = {V: 0}
    step = R.choice([3, 6, 9])
    theta = R.randrange(step)
    if tight:
        step = 2
        z[f] = 3
    for f in sorted(origin, key=pc, reverse=True):
        depth[f] = depth[par[f]] + z[f]
    marks = {f for f in origin if (depth[f]-theta-1)//step > (depth[par[f]]-theta-1)//step}
    fixed = {e for f in marks if sum(crossing(a, f) for a in M) > 1 for e in M if crossing(e, f)}
    rem = lambda: V ^ sum(e[0] for e in fixed)
    if fixed:
        C['multiple crossing cases'] += 1
    target = [P for P in allpm if fixed.issubset(P) and all(
        sum(crossing(e, f) for e in P) == sum(crossing(e, f) for e in M) for f in marks)]
    for it in range(4):
        W = rem()
        alive = {e for P in target for e in P if e not in fixed}
        clean = fillings(W, [e for e in E if not e[0] & ~W], marks)(W)
        assert set(clean) == {internal(P, W) for P in target}
        choices = []
        count = 1
        xi = R.choice([1, 4, 12, 31, 51])
        for U in components(W, alive):
            E1 = [e for e in alive if e[0] & U]
            F = [f & U for f in marks if 0 < (f & U) < U]
            if len(F) > len(set(F)):
                C['coincident cuts'] += 1
            F = set(F)
            assert all(pc(f)%2 for f in F)
            par1 = parents(U, F)
            pm = fillings(U, E1, F)
            P = set(pm(U))
            assert P == {internal(x, U) for x in target}
            count *= len(P)
            r = width(P, gain)
            arrows = set()
            must = False
            for f in F:
                for e in E1:
                    if not crossing(e, f):
                        continue
                    pair = [pm(b & ~e[0]) for b in (f, U ^ f)]
                    assert all(pair)
                    avg = [width(x, gain) for x in pair]
                    assert sum(avg) == width([x for x in P if e in x], gain) <= r
                    assert len(pair[0])*len(pair[1]) == sum(e in x for x in P)
                    C['two directions'] += 1
                    if e in M:
                        if min(avg) > xi:
                            choices.append(e)
                            must = True
                            assert sum(max(a-xi, 0) for a in avg) <= r-2*xi
                            C['double large'] += 1
                        if avg[0] > xi:
                            arrows.add(par1[f])
                        if avg[1] > xi:
                            arrows.add(f)
            if not must:
                assert (F | {U}) - arrows
            for X in F | {U}:
                sons = [a for a, v in par1.items() if v == X]
                bags = sons + list(bits(X ^ sum(sons))) + ([U ^ X] if U != X else [])
                assert all(pc(v)%2 for v in bags) and sum(bags) == U
                inside = defaultdict(list)
                pairs = {}
                for e in E1:
                    ports = [b for b in bags if e[0] & b]
                    if len(ports) == 1:
                        continue
                    pairs[e] = ports
                    for b in ports:
                        inside[b,e] = pm(b & ~e[0])
                        assert inside[b,e]
                        if X not in arrows and e in M:
                            assert width(inside[b,e], gain) <= xi
                got = set()
                def rec(bs, edges):
                    if not bs:
                        got.add(tuple(sorted(edges)))
                        return
                    b = bs[0]
                    for e, ports in pairs.items():
                        if b in ports and all(p in bs for p in ports):
                            for x, y in product(*(inside[p,e] for p in ports)):
                                rec([p for p in bs if p not in ports], edges + (e,) + x + y)
                rec(bags, ())
                assert got == P
                C['center reconstructions'] += len(got)
                C['centers'] += 1
                # Following all original positive sets separately is pessimistic
                # for sequential restriction, which can only discard more.
                loads = Counter()
                for f in origin:
                    if pc(f & U) % 2 == 0:
                        continue
                    Q = [b for b in bags if pc(f & b) % 2]
                    assert len(Q)%2
                    if 1 < len(Q) < len(bags)-1:
                        assert sum(Q) == f & U and not (f & U) & ~X
                        loads.update({b: z[f] for b in Q})
                        C['nontrivial projections'] += 1
                assert max(loads.values(), default=0) <= step
                qcheck(U, bags, inside)
        assert count == len(target)
        if not choices:
            choices = [e for e in M if e not in fixed and any(crossing(e, f) for f in marks)]
        if not choices:
            break
        e = R.choice(choices)
        fixed.add(e)
        C['forced labels'] += 1
        target = [a for a in target if e in a]
    C['graphs'] += 1


if __name__ == "__main__":
    for n, ncase in [(6,300), (8,800), (10,400), (12,200)]:
        for j in range(ncase):
            case(n, j % 4 == 0 and n < 12)
    for _ in range(80):
        case(10, True, True)
    print(dict(sorted(C.items())))

