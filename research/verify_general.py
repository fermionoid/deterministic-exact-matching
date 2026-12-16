"""Enumerative and structural checks for the subexponential general-graph draft.

No enumeration here is needed in the claimed algorithm. The auditor tests
small thresholds to exercise separations and final pins on manageable inputs.
"""
from collections import Counter
from itertools import combinations
from random import Random
import networkx as nx
import general_search as gs


def enumerated(V, E):
    """All witnesses, allowing arbitrary parallel edges. Order by edge ID."""
    if not V:
        return [()]
    u = min(V)
    out = []
    for i, (x, y, _) in enumerate(E):
        if u in (x, y) and x in V and y in V:
            for rest in enumerated(V-{x, y}, E):
                out.append((i,)+rest)
    return out


def cost(E, x):
    return sum(E[i][2] for i in x)


def touched(E, x):
    return {u for i in x for u in E[i][:2]}


def cycle_list(V, E, reference, family):
    """Take all one-cycle deviations. Record first edge preference and gain."""
    out = []
    initial = {u: i for i in reference for u in E[i][:2]}
    for alt in family:
        edges = set(alt) ^ set(reference)
        if not edges:
            continue
        G = nx.Graph()
        G.add_edges_from(E[i][:2] for i in edges)
        if not nx.is_connected(G):
            continue
        root = min(G)
        new = next(i for i in alt if root in E[i][:2])
        C = set(G)
        assert C <= V and len(C) == len(edges)
        out.append((root, C, new < initial[root], cost(E, alt)-cost(E, reference)))
    return sorted(out, key=lambda z: z[0])


def select(V, E, reference, family, p, q, stats):
    C = cycle_list(V, E, reference, family)
    free = set(V)
    pos = Counter()
    prefix = len(V)
    sigma = 1
    for r, U, earlier, gain in C:
        if earlier and U <= free and len(U) <= 2*p:
            assert gain
            s = 1 if gain > 0 else -1
            pos[s] += 1
            stats["selected"] += 1
            free -= U
            if pos[s] == q:
                prefix, sigma = r+1, s
                stats["thresholds"] += 1
                break
    late = 0
    for r, U, earlier, gain in C:
        if r >= prefix and U <= free and sigma*gain < 0 and len(U) <= 2*q:
            late += 1
            assert late < p
            free -= U
            stats["opposite"] += 1
    for r, U, earlier, gain in C:
        if U <= free:
            assert not (earlier and r < prefix and len(U) <= 2*p)
            assert not (r >= prefix and len(U) <= 2*q and sigma*gain < 0)
    return free, prefix, sigma


def split(V, E, allowed, M, a, avoid, stats):
    """Try small vertex sets independently of the path/clique lemma.

    On these tiny graphs a separator need not satisfy the asymptotic
    guarantee. This tests the conversion of a partition to independent
    regions, and whether imposing the pins in advance preserves decoding.
    """
    H = nx.Graph()
    H.add_nodes_from(V)
    H.add_edges_from(E[i][:2] for i in allowed)
    best = None
    for k in range(1, min(4, len(V))+1):
        for A in combinations(sorted(V), k):
            X = set(A)
            if not avoid <= X:
                continue
            blocks = list(nx.connected_components(H.subgraph(V-X)))
            deficit = len(X) - sum(len(B)%2 for B in blocks)
            mu = min(len(V)//2, len(V) - max(map(len, blocks), default=0))
            assert deficit >= 0
            rank = ((deficit+1)/mu, -mu, k, A)
            if best is None or rank < best[0]:
                best = rank, X, blocks, deficit, mu
    _, X, blocks, deficit, mu = best
    allX = {i for i in M if X.intersection(E[i][:2])}
    good = {}
    for j, B in enumerate(blocks):
        crossing = [i for i in allX if B.intersection(E[i][:2])]
        assert len(crossing)%2 == len(B)%2
        if len(crossing) == 1:
            good[j] = crossing[0]
    pins = allX - set(good.values())
    assert 2*len(pins) <= 3*deficit
    pins.update(i for j, i in good.items() if len(blocks[j]) > a)
    assert len(pins) <= 1.5*deficit + 1 + 2*mu/a
    remain = V - touched(E, pins)
    for W, ids in gs.allowed_parts(remain, E, allowed):
        if W & X:
            assert len(W) <= a or gs.partition(W, E, ids, a)
        else:
            assert any(W <= B for B in blocks)
            assert len(W) <= len(V)-mu
    if not pins:
        assert len(remain) and (len(V) <= a or gs.partition(V, E, allowed, a))
    stats["separations"] += 1
    stats["separation_pins"] += len(pins)
    return pins


def certify(V0, E, M0, family, a, R, q, stats):
    """Construct one trial from a known lexicographic witness and check it."""
    V, prefix, sign = select(V0, E, M0, family, R+1, q, stats)
    assert q > R
    t = cost(E, M0)

    def inside(W):
        S = {i for i in M0 if E[i][0] in W}
        assert touched(E, S) == W
        return S

    pins = inside(V0 - V)
    while V:
        groups = []
        for W, ids in gs.allowed_parts(V, E, range(len(E))):
            if len(W) <= a or gs.partition(W, E, ids, a):
                V -= W
                stats["retired"] += 1
            else:
                groups.append((W, ids))
        if not V:
            break
        u = min(V)
        if u < prefix:
            W, ids = next(pair for pair in groups if u in pair[0])
            i = min(i for i in ids if u in E[i][:2])
            if i in M0:
                V -= set(E[i][:2])
                stats["ordered"] += 1
                continue
            endpoints = set(E[i][:2])
            assert len(inside(W) - {j for j in inside(W) if endpoints.intersection(E[j][:2])}) == len(W)//2-2
            trials = [N for N in enumerated(W, E) if i in N]
            assert trials and min(len(set(N)-inside(W)) for N in trials) > R+1
            extra = split(W, E, ids, inside(W), a, endpoints, stats)
            assert extra
            pins.update(extra)
            V -= touched(E, extra)
            continue
        # In the suffix only a near matching obtained by opening one segment
        # needs a short augmentation. If this fails, test the separation step.
        W, ids = groups[0]
        reference = inside(W)
        all_PM = [M for M in enumerated(W, E) if set(M) <= set(ids)]
        optimum = min(all_PM, key=lambda M: sign*cost(E, M))
        delta = sign*(cost(E, reference)-cost(E, optimum))
        fault = False
        remaining = set(reference) - set(optimum)
        while remaining:
            index = min(remaining)
            start = E[index][0]
            path = []
            v = start
            while True:
                old = next(j for j in remaining if v in E[j][:2])
                remaining.remove(old)
                u = next(x for x in E[old][:2] if x != v)
                new = next(j for j in optimum if u in E[j][:2])
                path.append((old,new))
                v = next(x for x in E[new][:2] if x != u)
                if v == start:
                    break
            if len(path) <= q:
                assert sum(sign*(E[j][2]-E[i][2]) for i,j in path) >= 0
                continue
            window = q-R
            for j in range(len(path)):
                P = (path+path)[j:j+window]
                assert len(P) == window
                late = path[(j+len(P))%len(path)][0]
                tmp = (reference - {i for i, _ in P} - {late}) | {e for _,e in P}
                assert len(touched(E, tmp)) == len(W)-2 == 2*len(tmp)
                stats["segments"] += 1
                near = min(all_PM, key=lambda M: len(set(M)-tmp))
                if len(set(near)-tmp) > R:
                    fault = True
                    break
                assert len(set(near)-reference) <= q
                assert sign*(cost(E, near)-cost(E, reference)) >= 0
                assert sum(sign*(E[b][2]-E[c][2]) for c,b in P) >= -R
            if fault:
                break
        if fault:
            extra = split(W, E, ids, reference, a, set(), stats)
            assert extra
            V -= touched(E, extra)
            pins.update(extra)
            continue
        assert 0 <= delta and 2*delta*(q-R) <= len(W)*R
        current = all_PM
        used = 0
        while True:
            best = min(sign*cost(E, N) for N in current)
            if best == sign*cost(E, reference):
                break
            optimizers = [set(N) for N in current if sign*cost(E, N) == best]
            F = next(set(a0) for h in (1,2) for a0 in combinations(sorted(reference), h)
                     if all(not set(a0) <= N for N in optimizers))
            current = [N for N in current if F <= set(N)]
            pins.update(F)
            used += len(F)
        assert used <= 2*delta
        stats["near_optimal_pins"] += used
        V -= W
    trial = gs.decode(len(V0), E, sorted(pins), prefix, sign, scale=a)
    assert t in trial and gs.witness(V0, E, trial[t]) == t
    stats["decoded"] += 1
    return pins, prefix, sign


def sample(name, i):
    if name == "four":
        E = []
        for u,v in combinations(range(4), 2):
            E.extend((u,v,b) for b in (0,1) if i & (1<<b))
            i >>= 2
        return 4, E
    if name == "six":
        return 6, [(u,v,(i>>h)&1) for h,(u,v) in enumerate(combinations(range(6),2))]
    tag, size = name.split("_")
    n = int(size)
    rng = Random(i+618224)
    if tag == "rings":
        E = []
        for b in range(0, n, 6):
            E += [(b+j, b+(j+1)%6, (j%2)^int(b+6==n)) for j in range(6)]
        for _ in range(n//4):
            u, v = rng.sample(range(n),2)
            E.append((u,v,rng.randint(0,1)))
    else:
        E = [(j, j+1, rng.randrange(2)) for j in range(0,n,2)]
        density = rng.randint(18,65)
        for u,v in combinations(range(n),2):
            if rng.randrange(100) < density:
                E.append((u,v,rng.randrange(2)))
    rng.shuffle(E)
    return n, E


def run(family, start, stop):
    cnt = Counter()
    ex = {}
    for i in range(start, stop):
        n, E = sample(family, i)
        V = set(range(n))
        family_pm = enumerated(V, E)
        first = {}
        for witness in family_pm:
            first.setdefault(cost(E, witness), witness)
        cnt["cases"] += 1
        cnt["totals"] += len(first)
        if family in ("four","six"):
            stats = Counter()
            found = gs.all_totals(n, E, stats=stats)
            assert found.keys() == first.keys()
            for t, M in found.items():
                assert gs.witness(V, E, M) == t
            cnt["trials"] += stats["trials"]
            continue
        for t, M in first.items():
            old = cnt["separations"], cnt["segments"]
            certify(V, E, M, family_pm, 3, 1+(i%2), 2+(i%2), cnt)
            if old[0] < cnt["separations"]:
                ex.setdefault("separator", [i,t])
            if old[1] < cnt["segments"]:
                ex.setdefault("segment", [i,t])
    return dict(cnt), ex


def check_parameters():
    """Reconcile the edge cap with the endpoint budget in Recovery/Theorem."""
    sizes = {0, 1, 2, 100, 1000}
    for i in range(10, 2049, 7):
        sizes.update(((1 << i) - 1, 1 << i, (1 << i) + 1))
        # Keep the bit length fixed on both sides of a rounding threshold.
        u = 2**i
        L0 = 4*i+1
        while True:
            value = u**4*(L0+1)**2
            new = (2*value-1).bit_length()
            if new==L0:
                break
            L0=new
        sizes.update((value-1, value, value+1))
    for n in sizes:
        lim = gs.parameters(n)
        a,L,R,p,q,K = (lim.scale, lim.levels, lim.radius, lim.short, lim.long, lim.pins)
        assert n <= 2**L and L >= 1
        assert a >= 4*(L+1) and a**4*(L+1)**2 >= n
        assert a == 4*(L+1) or (a-1)**4*(L+1)**2 < n
        assert R == 512*a*(L+1)**2
        assert gs.local_limit(n) == a or K == n//2
        assert p == R+1 and (q-R)*(L+1) == a*R
        endpoints = (2*q-1)*(2*p)+(p-1)*(2*q)+(576*L+2*(L+1))*n//a
        assert K == min(n//2, endpoints//2)
    return len(sizes)


def scales():
    """Sum the stage allowances two ways and check the level drop."""
    cnt = Counter()
    for L in range(1, 101):
        for a in (4*(L+1), 17*(L+1)+1, (1 << L)+1000):
            costs = [80*a*(L+1)//(g+1) for g in range(L+1)]
            tail = [sum(costs[j:]) for j in range(L+1)]
            assert sum(tail)==sum((g+1)*price for g,price in enumerate(costs))
            assert 1+sum(2*(2*s+21) for s in tail)<=512*a*(L+1)**2
            cnt["levels"] += 1
    for m in range(2, 258):
        h = (m-1).bit_length()
        for z in range(1, (m+1)//2):
            # One component of size m-z keeps h levels. The rest needs l.
            l = (z-1).bit_length()
            assert l < h and m <= (1 << (h+1-l))*z
            assert 192*(h+2-l) <= 576*(h-l)
            cnt["splits"] += 1
    return cnt


def moving_windows():
    """The leading constant in the local gap bound is attained in the limit."""
    counts = Counter()
    for b in (3, 4, 5, 6, 32, 127):
        base = {(2*j,2*j+1) for j in range(b)}
        red = (0,1)
        ring = {tuple(sorted((2*j+1,(2*j+2)%(2*b)))) for j in range(b)}
        blue = (base - {red}) | ring
        assert len(blue)==2*b-1 and not blue.intersection({red})
        # Blue support is a path, which also certifies uniqueness for large b.
        graph = nx.Graph(list(blue))
        assert nx.is_connected(graph) and max(dict(graph.degree()).values())==2
        V = set(range(2*b))
        q, R, width = b-1, 1, b-2
        if b <= 6:
            E = [(i,j,int((i,j) not in blue)) for i,j in combinations(sorted(V),2)]
            full = enumerated(V,E)
            for matching in full:
                counts["perfect"] += 1
                used = {E[i][:2] for i in matching}
                assert (cost(E,matching)==0) == (used==ring)
                assert len(used-base)>q or cost(E,matching)>=1
        for j in range(b):
            before = {(2*(i%b),2*(i%b)+1) for i in range(j,j+width+1)}
            after = {tuple(sorted((2*(i%b)+1,2*((i+1)%b)))) for i in range(j,j+width)}
            opened = (base-before) | after
            exposed = V - {x for e in opened for x in e}
            assert len(exposed)==2 and len(opened)==b-1
            repaired = opened | {tuple(sorted(exposed))}
            assert len(repaired-base) <= q and len(repaired-blue) >= 1
            assert len(before-blue) - len(after-blue) <= R
            counts["windows"] += 1
        assert (q-R)*1 <= b*R
    return counts


def segment_example():
    """A four-pair exchange in an allowed K8, in both choices of sign."""
    E = []
    for u in (0, 6, 12):
        E.extend((u+2*j+1, u+(2*j+2)%6, 1) for j in range(3))
        E.extend((u+2*j, u+2*j+1, 0) for j in range(3))
    E.extend([(18,19,1), (20,21,0), (19,20,0), (21,18,0)])
    W = set(range(22,30))
    diag = [(22+2*j,23+2*j) for j in range(4)]
    for j, (u,v) in enumerate(diag):
        E.append((u,v,int(j == 0)))
    cycle = {tuple(sorted((v,diag[(j+1)%4][0]))) for j, (_,v) in enumerate(diag)}
    for u,v in combinations(sorted(W),2):
        if (u,v) not in diag:
            E.append((u,v,int((u,v) not in cycle)))
    V = set(range(30))
    counts = Counter()
    for reverse in (False, True):
        data = [(u,v,w^int(reverse)) for u,v,w in E]
        matches = enumerated(V, data)
        target = 13 if reverse else 2
        ref = next(x for x in matches if cost(data, x) == target)
        pins, prefix, sign = certify(V, data, ref, matches, 3, 2, 3, counts)
        assert prefix == 13 and sign == (-1 if reverse else 1)
        assert len(pins) == 12
    assert counts["segments"] == 8 and counts["near_optimal_pins"] == 2
    assert counts["opposite"] == 2
    return counts


def example():
    """A small assignment with nonbipartite factor-critical blocks."""
    E = []
    for b in (0, 3):
        E += [(b+j,b+(j+1)%3,int((j+b)%2)) for j in range(3)]
    E += [(x, u, int((x+u)%2)) for x in (6,7) for u in range(6)]
    V = set(range(8))
    W, ids = gs.allowed_parts(V,E,range(len(E)))[0]
    assert W == V
    data = gs.partition(V,E,ids,3)
    assert data and data[0] == [6,7]
    truth = {cost(E,x) for x in enumerated(V,E)}
    for use_small in (True,False):
        result = gs.slot_totals(V,E,ids,data,small=use_small)
        assert result.keys() == truth
    return sorted(truth)


CHECKS = (
    ("four", 4096), ("six", 32768), ("mix_8", 1600),
    ("mix_10", 1400), ("mix_12", 400), ("rings_18", 400),
)

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print("budget checks:", check_parameters())
    print("scale checks:", dict(scales()))
    print("two triangles:", example())
    print("signed suffix:", dict(segment_example()))
    print("cyclic windows:", dict(moving_windows()))
    for family, size in CHECKS:
        print(family, run(family, 0 if args.full else 5, size if args.full else 9))
