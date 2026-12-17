"""Independent finite tests of sections 38.2-38.7, especially the free port.

This is an exponential checker, not the polynomial matching subroutine.
It enumerates all barrier incidences, including ones that cannot extend.
Internal matching tables are computed from scratch on their own edge sets.
Use python3 -B verify_defects.py.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

rng = Random(3869)
stats = Counter()


def edge(a, b):
    return min(a, b), max(a, b)


def ends(M):
    return {v for e in M for v in e}


def match(V, edges, required=None):
    """Match every required point exactly once, using no other edges."""
    if required is None:
        required = V
    if not required:
        yield frozenset()
        return
    a = min(required)
    for b in sorted(V - {a}):
        e = edge(a, b)
        if e in edges:
            for rest in match(V - {a, b}, edges, required - {a, b}):
                yield rest | {e}


def price(E, M):
    return sum(E[e] for e in M)


def brute(V, E, D, F):
    assert D <= V and len(ends(F)) == 2*len(F) and not D & ends(F)
    assert all(e in E and set(e) <= V for e in F)
    return {price(E, M | F) for M in match(V - D - ends(F), E)}


def plus(A, B):
    return {x+y for x in A for y in B}


def linked(E, e, v):
    return any(edge(x, v) in E for x in e)


def check_links(V, E, D, assoc, d):
    assert len(D) <= d and len(D) % 2 == 0
    assert len(set(assoc.values())) == len(assoc)
    for e, v in assoc.items():
        assert v in D and e in E and linked(E, e, v)
    return brute(V, E, D, set(assoc))


def check(B, parts, edges, reps):
    V = B.union(*parts)
    owner = {v: i for i, U in enumerate(parts) for v in U}
    def key(e):
        return e[0], owner[e[1]]
    assert max(B) < min(owner)
    pm = list(match(V, edges))
    assert pm
    allowed = set().union(*pm)
    # Vertex potentials, a constant per tight odd cut, arbitrary forbidden fees.
    potentials = {v: rng.randrange(-3, 4) for v in sorted(V)}
    E = {e: (sum(potentials[x] for x in e) if e in allowed
             else rng.randrange(-12, 13)) for e in sorted(edges)}
    for U in parts:
        k = rng.randrange(-4, 5)
        for e in E:
            if len(U.intersection(e)) == 1:
                E[e] += k
    W, = {price(E, M) for M in pm}
    ports = {v for x, v in allowed if x in B}
    base = {owner[v]: x for x, v in pm[0] if x in B}
    blocks = {x: {x} for x in B}
    for x, v in allowed:
        if x in B:
            blocks[x].add(base[owner[v]])
    for _ in B:
        for x in B:
            blocks[x] = set().union(*(blocks[y] for y in blocks[x]))
    nodes = []
    for i, U in enumerate(parts):
        K = blocks[base[i]]
        Q = {e: E[e] for e in E if set(e) <= U}
        a = {}
        for v in U & ports:
            a[v], = brute(U, Q, {v}, set())
            Q[-1, v] = W-a[v]
        assert brute(U | {-1}, Q, set(), set()) == {W}
        nodes.append((K, Q, a))
    stats['graphs'] += 1
    for D, assoc in reps(V, E):
        F = set(assoc)
        d = len(D)
        truth = brute(V, E, D, F)
        found = set()
        stats['queries'] += 1
        stats['multiple values'] += (len(truth) > 1)
        for M in match(V-D, E, B-D):
            if not {e for e in F if B.intersection(e)} <= M:
                continue
            if ends(F-M) & ends(M):
                continue
            if any(len((D | ends(M)) & U) % 2 == 0 for U in parts):
                continue
            stats['patterns'] += 1
            total = {price(E, M)}
            for i, U in enumerate(parts):
                K, Q, a = nodes[i]
                q = -1
                L = U | {q}
                sub = {e: assoc[e] for e in F if set(e) <= U}
                lost = {e for e in sub if assoc[e] in B}
                T = {e for e in M if e[1] in U}
                marks = {v for x, v in T}
                drop = (D & U) | marks | {q}
                fix = set(lost)
                child = {e: sub[e] for e in sub if e not in fix}
                shift = 0
                free = False
                if len(drop) + 2*len(lost) <= d:
                    stats['ordinary'] += 1
                elif K & D:
                    e = next(e for e in lost if sub[e] in K)
                    fix.remove(e)
                    child[e] = q
                    stats['relink'] += 1
                else:
                    use = sorted(e for e in T if e in allowed)
                    assert use
                    x, v = use[0]
                    drop -= {q, v}
                    shift = -Q[q, v]
                    if len(use) >= 2:
                        child[q, v] = use[1][1]
                        stats['two ports'] += 1
                    elif (x, v) in F:
                        child[q, v] = assoc[x, v]
                        stats['forced port'] += 1
                    elif any(e[0] in K for e in F):
                        e = next(e for e in F if e[0] in K)
                        child[q, v] = assoc[e]
                        stats['other forced'] += 1
                    else:
                        free = True
                        stats['free'] += 1
                drop |= ends(fix)
                values = check_links(L, Q, drop, child, d)
                values = {p+shift+price(E, fix) for p in values}
                direct = brute(U, E, (D & U) | marks, set(sub))
                if free:
                    # Keeping the initial K-completion price and subtracting
                    # the initial proxy fee is exactly the C_K - W offset.
                    assert direct <= values
                    stats['free changes costs'] += (direct != values)
                else:
                    assert direct == values
                total = plus(total, values)
            assert total <= truth, (B, parts, E, D, F, M, truth, total)
            found.update(total)
        assert found == truth, (B, parts, E, D, assoc, truth, found)


def cases(V, E):
    for d in (2, 4):
        if d >= len(V):
            continue
        sets = list(combinations(sorted(V), d))
        for D in rng.sample(sets, min(len(sets), 15)):
            D = set(D)
            yield D, {}
            pairs = [(e, v) for e in E if not D.intersection(e)
                     for v in sorted(D) if linked(E, e, v)]
            rng.shuffle(pairs)
            assoc = {}
            for e, v in pairs:
                if v not in assoc.values() and not ends(assoc).intersection(e):
                    assoc[e] = v
                    yield D, dict(assoc)
                if len(assoc) == 2:
                    break


def generated():
    for _ in range(180):
        k = rng.randrange(2, 5)
        B = set(range(k))
        parts = []
        E = {e for e in combinations(range(k), 2) if rng.random() < .28}
        p = k
        for i in range(k):
            l = rng.choice((1, 1, 3, 3, 5)) if p + k-i <= 10 else 1
            U = set(range(p, p+l))
            parts.append(U)
            if l > 1:
                E.update(edge(p+j, p+(j+1) % l) for j in range(l))
            E.update(e for e in combinations(sorted(U), 2) if rng.random() < .16)
            E.add((i,p))
            E.update((x,v) for x in B for v in U if rng.random() < .24)
            p += l
        check(B, parts, E, cases)


def split_cases():
    # Two cliques meeting at the separator 0,1.  Distinct potentials on
    # the shared vertices can give two different values after deletion.
    for sizes in ((2,2), (2,4), (4,4)):
        n = 2 + sum(sizes)
        V, ab = set(range(n)), {0,1}
        X = set(range(2, 2+sizes[0]))
        Y = V-X-ab
        for real in (False, True):
            E, children = {}, []
            for U, c in ((X,3), (Y,-5)):
                pot = {v: rng.randrange(-3,4) for v in U}
                pot.update({0:c, 1:7-c})
                sub = {e:sum(pot[v] for v in e)
                       for e in combinations(sorted(U | ab),2)}
                E.update({e:w for e,w in sub.items() if e != (0,1)})
                P = set(sub) - {(0,1)}
                if U == X and real:
                    P.add((0,1))
                    E[0,1] = 7
                A, = brute(U, sub, set(), set())
                children.append((U, sub, P, A))
            W, = brute(V, E, set(), set())
            assert W - sum(a for _,_,_,a in children) == 7
            for d in (0,2,4):
                for D in map(set, combinations(range(n),d)):
                    for Z in [set(), *[{e} for e in E if D.isdisjoint(e)]]:
                        p = len(D) + 2*len(Z)
                        truth = brute(V, {e:w for e,w in E.items() if e not in Z}, D, set())
                        stats['split queries'] += 1
                        found = set()
                        for i,(U,sub,P,_) in enumerate(children):
                            if D <= U and Z <= P:
                                # If the true ab edge is banned, the parallel
                                # virtual one at the same price remains free.
                                R = {e:w for e,w in sub.items() if e not in Z or e==(0,1)}
                                found = plus(brute(U | ab,R,D,set()), {children[1-i][3]})
                                stats['free virtual'] += 1
                                break
                        else:
                            for labels in product((0,1),repeat=len(ab-D)):
                                assign = dict(zip(sorted(ab-D), labels))
                                sums = {0}
                                for i,(U,sub,P,_) in enumerate(children):
                                    drop = (D & U) | {v for v in ab if assign.get(v)!=i}
                                    if len(drop)%2:
                                        sums = set()
                                        break
                                    ban = int(not (drop & ab))
                                    assert len(drop)+2*len(Z & P)+2*ban <= p
                                    R = {e:sub[e] for e in P-Z}
                                    sums = plus(sums, brute(U | ab, R, drop, set()))
                                found.update(sums)
                        assert truth == found


if __name__ == '__main__':
    generated()
    split_cases()
    print(stats)
    for cat in ('free changes costs', 'relink', 'forced port', 'two ports',
                'other forced', 'multiple values'):
        assert stats[cat]
