"""Exact Matching with a linear number of vertices in the degree-sum defect.

Research draft · Awaiting independent review. Read degree-gap.md for the
polynomial reduction and its large exponents. Only --solve runs the exponential
subset algorithm on the kernel. The full problem remains open.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, product

import networkx as nx

import robust_search as rs
from general_search import local_totals, perfect, union_totals, witness


def key(u, v, w):
    return (min(u, v), max(u, v), w)


def points(E, M):
    return {v for i in M for v in E[i][:2]}


def checked(n, E, M):
    M = tuple(M)
    if any(type(i) is not int or not 0 <= i < len(E) for i in M):
        raise ValueError("invalid edge index")
    return witness(set(range(n)), E, M)


class Input:
    def __init__(self, n, edges):
        self.n = n
        self.V = set(range(n))
        self.E = tuple(tuple(e) for e in edges)
        self.H = rs.underlying(n, self.E)
        self.N = {u: set(self.H[u]) for u in self.V}
        self.index = {}
        self.color = {}
        for i, (u, v, w) in enumerate(self.E):
            self.index.setdefault(key(u, v, w), i)
            self.color[u, v] = self.color[v, u] = w
        self.ids = tuple(self.index.values())

    def optima(self):
        return tuple(perfect(self.V, self.E, self.ids, sign) for sign in (1, -1))


def greedy(G, ids):
    taken = set()
    result = []
    for i in ids:
        u, v, _ = G.E[i]
        if u not in taken and v not in taken:
            taken.update((u, v))
            result.append(i)
    return result


class Shape:
    """The two forms in Section 3. The complement of all blocks is P."""

    def __init__(self, G, blocks, bip):
        self.G = G
        self.bip = bip
        self.B = [[set(D) for D in block] for block in blocks]
        if len(blocks) > 2 or any(len(z) != 1+int(bip) for z in self.B):
            raise ValueError("incorrect block form")
        self.at = {v: (j, a) for j, b in enumerate(self.B)
                   for a, D in enumerate(b) for v in D}
        if (not self.at.keys() <= G.V or
                sum(len(D) for b in self.B for D in b) != len(self.at)):
            raise ValueError("blocks must be disjoint subsets of V")
        self.P = G.V - self.at.keys()
        self.k = self.misses()

    def move(self, vertices):
        for v in set(vertices) - self.P:
            j, a = self.at.pop(v)
            self.B[j][a].remove(v)
            self.P.add(v)

    def misses(self):
        return max((len(b[-1]-self.G.N[x]) for b in self.B for x in b[0]), default=0)

    def s(self):
        p = len(self.P)
        raw = 2*p if not self.bip else 3*p+sum(len(B)-len(A) for A, B in self.B)
        return max(1, self.k, raw)

    def ordinary(self, x, y):
        if x in self.P or y in self.P:
            return False
        j, a = self.at[x]
        l, b = self.at[y]
        return j == l and (not self.bip or a != b)

    def ordinary_ids(self):
        return tuple(i for i in self.G.ids if self.ordinary(*self.G.E[i][:2]))

    def special(self, x, y):
        if not self.bip or x in self.P or y in self.P:
            return False
        j, a = self.at[x]
        l, b = self.at[y]
        return a == b == 1 and (len(self.B) == 1 or j != l)

    def valid(self, K=None):
        if K is not None and (len(self.P) > K or self.k > K or
                (self.bip and sum(len(B)-len(A) for A, B in self.B) > K)):
            return False
        return all(u in self.P or v in self.P or self.ordinary(u, v) or self.special(u, v)
                   for u, v, _ in self.G.E)


def propose(G, blocks, bip, conflicts, limit):
    S = Shape(G, blocks, bip)
    cross = (i for i in G.ids if conflicts(*G.E[i][:2]))
    S.move(points(G.E, greedy(G, cross)))
    S.move([x for b in S.B for x in b[0] if len(b[-1]-G.N[x]) > limit])
    S.k = S.misses()
    return S


def candidates(G, left, D):
    """Try the descriptions in Section 3.1 without finding a failed repair."""
    V = G.V
    priority = lambda u: (len(G.N[u]), u)
    if left is None:
        yield Shape(G, [(V,)], False)
        for x in sorted(V, key=priority):
            A = G.N[x] | {x}
            yield propose(G, [(A,), (V-A,)], False,
                          lambda u, v: (u in A) != (v in A), 12*D)
            C = V-G.N[x]
            yield propose(G, [(C, V-C)], True,
                          lambda u, v: u in C and v in C, 4*D)
        return
    right = V-left
    for A, B in [(left, right), (right, left)]:
        yield propose(G, [(A, B)], True, lambda u, v: False, 2*D)
    for x, y in product(sorted(left, key=priority), sorted(right, key=priority)):
        if y in G.N[x]:
            continue
        A1 = left-G.N[y]
        A2 = right-G.N[x]
        yield propose(G, [(A1, right-A2), (A2, left-A1)], True,
                      lambda u, v: (u in A1 and v in A2) or (v in A1 and u in A2), 2*D)


def describe(G, bipartite):
    if bipartite is None:
        bipartite = nx.is_bipartite(G.H)
    left = None
    if bipartite:
        sides = nx.bipartite.color(G.H)
        left = {v for v in G.V if not sides[v]}
        if len(left)*2 != G.n:
            raise ValueError("expected a balanced bipartite graph")
    val = rs.degree_sum(G.H, left)
    defect = 0 if val is None else max(0, (G.n if left is None else len(left))-val)
    D = defect+1280
    # A low-degree pivot often exposes an almost complete block immediately.
    # Continue until a valid shape is found, then compare a small shortlist.
    best = None
    for i, S in enumerate(candidates(G, left, D)):
        if S.valid(64*D) and (best is None or S.s() < best.s()):
            best = S
        if best is not None and (best.s() == 1 or i >= 2):
            break
    return best, defect


def prices(S):
    """Find and verify xor labels. Also works on small or disconnected blocks."""
    G = S.G
    adj = defaultdict(list)
    for i in S.ordinary_ids():
        u, v, w = G.E[i]
        adj[u].append((v, w))
        adj[v].append((u, w))

    def attempt(b, theta):
        h = {}
        for root in sorted(set.union(*b)):
            if root in h:
                continue
            h[root] = 0
            todo = [root]
            for u in todo:
                for v, w in adj[u]:
                    x = h[u] ^ w ^ theta
                    if v not in h:
                        todo.append(v)
                        h[v] = x
                    elif h[v] != x:
                        return None
        return h

    h, theta = {}, []
    for b in S.B:
        for bit in ([0] if S.bip else [0, 1]):
            trial = attempt(b, bit)
            if trial is not None:
                h.update(trial)
                theta.append(bit)
                break
        else:
            return None
    return h, theta


def prepare(S):
    if S.bip:
        S.move([v for A, B in S.B for v in B if 8*len(A-S.G.N[v]) > len(A)])
    while True:
        small = next((set.union(*b) for b in S.B
                      if any(b) and min(map(len, b)) < 48*S.s()+40), None)
        if small is None:
            break
        S.move(small)


def unit_packing(S):
    """A maximal vertex-disjoint set of parallel changes and unit four-cycles."""
    G = S.G
    active = set(S.at)
    out = []
    for u, v, w in G.index:
        if (w == 0 and u in active and v in active and
                S.ordinary(u, v) and (u, v, 1) in G.index):
            out.append(((G.index[u, v, 0],), (G.index[u, v, 1],)))
            active -= {u, v}
    for b in S.B:
        for u, v in combinations(sorted(b[0] & active), 2):
            if u not in active or v not in active:
                continue
            first = {}
            for x in sorted(active & b[-1] & G.N[u] & G.N[v]):
                z = G.color[u, x] ^ G.color[v, x]
                if 1-z in first:
                    y = first[1-z]
                    choices = [(G.index[key(u, i, G.color[u, i])],
                                G.index[key(v, j, G.color[v, j])])
                               for i, j in [(x, y), (y, x)]]
                    choices.sort(key=lambda M: sum(G.E[e][2] for e in M))
                    out.append(tuple(choices))
                    active -= {u, v, x, y}
                    break
                first[z] = x
    return out


def near_end(G, out, initial, sign, distance):
    """Search only branches raising the signed minimum, by one or two pins."""
    origin = sign * witness(G.V, G.E, initial)
    wanted = {sign*(origin+i) for i in range(distance+1)} - out.keys()
    if not wanted:
        return

    def visit(V, fixed, value):
        if not wanted or value >= max(sign*t for t in wanted):
            return
        ids = tuple(i for i in G.ids if points(G.E, (i,)) <= V)
        for count in (1, 2):
            for F in combinations(ids, count):
                used = points(G.E, F)
                if len(used) != 2*count:
                    continue
                N = perfect(V-used, G.E, ids, sign)
                if N is None:
                    continue
                t = witness(G.V, G.E, fixed+F+N)
                if sign*t <= value or sign*t > origin+distance:
                    continue
                out.setdefault(t, fixed+F+N)
                wanted.discard(t)
                visit(V-used, fixed+F, sign*t)
                if not wanted:
                    return

    visit(G.V, (), origin)


def rich(S, pack, ends, info):
    G = S.G
    ids = S.ordinary_ids()
    ordinary = set(ids)
    outside = [tuple(i for i in M if i not in ordinary) for M in ends]
    covered = set.union(*(points(G.E, F) for F in outside))
    usable = [(A, B) for A, B in pack if not (points(G.E, A) & covered)]
    assert len(usable) >= 3*S.s()+4
    reserve = {0: ()}
    W = set()
    for A, B in usable[:4]:
        D = points(G.E, A)
        W |= D
        reserve = union_totals(reserve, {witness(D, G.E, M): M for M in (A, B)})
    assert len(reserve) == 5
    out = {}
    limits = []
    for F in outside:
        D = points(G.E, F)
        tab = rs.interpolation(G.V-W-D, G.E, ids)
        combined = union_totals(union_totals({witness(D, G.E, F): F}, tab), reserve)
        a, b = min(combined), max(combined)
        assert len(combined) == b-a+1 and b-a >= 3*S.s()+4
        out.update(combined)
        limits.append((a, b))
    assert len(out) == max(out)-min(out)+1
    lo, hi = (witness(G.V, G.E, M) for M in ends)
    below, above = min(out)-lo, hi-max(out)
    assert 0 <= below <= 24 and 0 <= above <= 24
    info.update(intervals=limits, distances=[below, above])
    out[lo], out[hi] = ends
    near_end(G, out, ends[0], 1, below)
    near_end(G, out, ends[1], -1, above)
    return out


def types(S, h):
    D = defaultdict(set)
    for x, (j, a) in S.at.items():
        D[j, a, h[x]].add(x)
    return D


def second_bound(S):
    """Only occupied second-shore positions can obstruct a special edge."""
    if not S.bip:
        return 0
    A = set().union(*(b[0] for b in S.B))
    return sum(len(Y)-len(X) for X, Y in S.B) + sum(
        bool(A & S.G.N[x]) for x in S.P)


def clean(S, h, info):
    """Columns, first-shore types and special classes in Section 5.1.

    A type already complete at all its tested rows needs no lower size bound.
    """
    G = S.G
    if S.bip:
        bad = set()
        for (j, a, _), D in types(S, h).items():
            if not a:
                bad.update(y for y in S.B[j][1] if 4*len(D-G.N[y]) > len(D))
        info["bad_columns"] = len(bad)
        S.move(bad)
    while True:
        s = S.s()
        D = types(S, h)
        small = next((U for (j, a, _), U in D.items()
                      if a == 0 and len(U) <= 4*s and
                      any(S.B[j][-1] - G.N[u] - {u} for u in U)), None)
        if small is not None:
            S.move(small)
            continue
        classes = defaultdict(list)
        for i in G.ids:
            u, v, w = G.E[i]
            if S.special(u, v):
                ends = tuple(sorted([(*S.at[u], h[u]), (*S.at[v], h[v])]))
                classes[ends, w].append(i)
        saved = []
        second = second_bound(S)
        need = max(0, second-1)
        for ids in classes.values():
            chosen = greedy(G, ids)
            if len(chosen) < need:
                S.move(points(G.E, chosen))
                break
            saved.extend(chosen[:need])
        else:
            info.update(special_classes=len(classes), special_saved=len(saved),
                        second_bound=second)
            return D, saved


def protect(S, D, saved):
    """Maximum matchings for all colored exceptional assignments."""
    G = S.G
    at = {v: i for i in D for v in D[i]}
    boards = {i: nx.Graph() for i in D}
    external = list(saved)
    for i in G.ids:
        u, v, w = G.E[i]
        if u in S.P and v in S.P:
            external.append(i)
        elif (u in S.P) != (v in S.P):
            x, y = (u, v) if u in S.P else (v, u)
            boards[at[y]].add_edge((x, w), y)
    for H in boards.values():
        # A maximum matching in the unweighted graph. Every right vertex
        # matched by it can be used by any edge at that vertex.
        chosen = nx.max_weight_matching(H, maxcardinality=True)
        right = {x for e in chosen for x in e if type(x) is int}
        for u, v in H.edges:
            x, y = (u, v) if type(v) is int else (v, u)
            if y in right:
                external.append(G.index[key(x[0], y, x[1])])
    return external


def trim(bip, sizes, guards, theta):
    """Population rules. Return kept sizes, offset and half-interval length."""
    n = dict(sizes)
    free = lambda i: n[i]-guards[i]
    if not bip:
        t = min(map(free, n))//2*2
        for i in n:
            n[i] -= t
        i = min(n, key=free)
        j = 0, 1-i[1]
        u = max(0, free(j)-n[i])//2*2
        n[j] -= u
        return n, theta*(u//2), t//2

    assert theta == 0
    t = min(map(free, n))
    for i in n:
        n[i] -= t
    a, x = min(n, key=free)
    d = n[a, x]
    other = a, 1-x
    shift = 0
    for y in (0, 1):
        j = 1-a, y
        u = min(free(other), max(0, free(j)-d))
        n[other] -= u
        n[j] -= u
        shift += u*((1-x) ^ y)
    return n, shift, t


def ideal(bip, populations, theta, total):
    """Construct a complete two-type ordinary matching of the specified cost."""
    D = {i: list(sorted(v)) for i, v in populations.items()}
    out = []
    if not bip:
        X, Y = D[0, 0], D[0, 1]
        mixed = (len(X)+len(Y))//2-total if theta else total
        assert 0 <= mixed <= min(len(X), len(Y))
        for _ in range(mixed):
            out.append((X.pop(), Y.pop()))
        for T in (X, Y):
            assert len(T) % 2 == 0
            while T:
                out.append((T.pop(), T.pop()))
    else:
        assert theta == 0
        x, y = len(D[0, 0]), len(D[1, 0])
        z = (x+y-total)//2
        assert x+y-2*z == total
        for i, j, k in [(0, 0, z), (0, 1, x-z), (1, 0, y-z), (1, 1, len(D[0, 1])-y+z)]:
            assert k >= 0
            for _ in range(k):
                out.append((D[0, i].pop(), D[1, j].pop()))
        assert not any(D.values())
    return out


def repair(S, h, pairs, stats):
    """Remove missing ordinary edges by swapping equal types."""
    G = S.G
    pairs = list(pairs)
    for i, (u, v) in enumerate(pairs):
        if v in G.N[u]:
            continue
        for j, (x, y) in enumerate(pairs):
            choices = [(x, y)] if S.bip else [(x, y), (y, x)]
            move = next(((a, b) for a, b in choices if h[u] == h[a] and
                         S.at[u] == S.at[a] and v in G.N[a] and b in G.N[u]), None)
            if move is not None:
                a, b = move
                pairs[i], pairs[j] = (a, v), (u, b)
                stats["swaps"] = stats.get("swaps", 0)+1
                break
        else:
            raise AssertionError("no same-type replacement for a missing edge")
    return [G.index[key(u, v, G.color[u, v])] for u, v in pairs]


@dataclass
class Kernel:
    G: Input
    info: dict
    solved: dict | None = None
    n: int = 0
    edges: tuple = ()
    alpha: int = 0
    L: int = 0
    plan: tuple = ()

    def lift(self, M, extra=0):
        """Lift a matching of H and an even increment from [0, 2 L]."""
        if self.solved is not None:
            raise ValueError("already solved, use solved or recover")
        M = tuple(M)
        total = checked(self.n, self.edges, M)
        if type(extra) is not int or extra % 2 or not 0 <= extra <= 2*self.L:
            raise ValueError("invalid increment")
        S, h, theta, labels, steps = self.plan
        ext = []
        local = Counter()
        for i in M:
            x, y, w = self.edges[i]
            u, v = labels[x], labels[y]
            if S.ordinary(u, v):
                local[S.at[u][0]] += w
            else:
                ext.append(self.G.index[key(u, v, w)])
        used = points(self.G.E, ext)
        result = list(ext)
        left = extra
        for j, b in enumerate(S.B):
            offset, length = steps[j]
            take = min(left, 2*length)
            left -= take
            D = {(a, x): {u for u in U-used if h[u] == x}
                 for a, U in enumerate(b) for x in (0, 1)}
            pairs = ideal(S.bip, D, theta[j], local[j]+offset+take)
            result.extend(repair(S, h, pairs, self.info))
        if left or checked(self.G.n, self.G.E, result) != total+self.alpha+extra:
            raise AssertionError("incorrect lift")
        return tuple(sorted(result))

    def table(self):
        """Optional exponential step. List the complete spectrum with witnesses."""
        if self.solved is not None:
            return self.solved
        U = set(range(self.n))
        out = {}
        for t, M in local_totals(U, self.edges, range(len(self.edges))).items():
            for z in range(0, 2*self.L+1, 2):
                if t+self.alpha+z not in out:
                    out[t+self.alpha+z] = self.lift(M, z)
        return out

    def interval(self, r):
        if type(r) is not int:
            raise ValueError("expected an integer target")
        f = r-self.alpha
        a = max(0, f-self.n//2)
        b = min(2*self.L, f)
        return a+a%2, b-b%2

    def instance(self, r):
        """The one-instance decision kernel from Section 8."""
        u, v = self.interval(r)
        if self.solved is not None or u > v:
            yes = self.solved is not None and r in self.solved
            return dict(n=2, edges=[[0, 1, 0]], r=0 if yes else 1)
        edges = list(self.edges)
        n = self.n
        for _ in range((v-u)//2):
            edges.extend(((n, n+1, 0), (n+1, n+2, 1), (n+2, n+3, 0), (n+3, n, 1)))
            n += 4
        return dict(n=n, edges=edges, r=r-self.alpha-u)

    def recover(self, r, ids):
        J = self.instance(r)
        ids = tuple(ids)
        if checked(J["n"], J["edges"], ids) != J["r"]:
            raise ValueError("the kernel witness has the wrong count")
        if self.solved is not None:
            return self.solved[r]
        base = tuple(i for i in ids if i < len(self.edges))
        return self.lift(base, r-self.alpha-checked(self.n, self.edges, base))


def compress(S, labels, info):
    G = S.G
    h, theta = labels
    D, saved = clean(S, h, info)
    external = protect(S, D, saved)
    protected = points(G.E, external) - S.P
    keep = set(S.P)
    steps = []
    edges = [G.E[i] for i in external]
    for j, b in enumerate(S.B):
        groups = {(a, x): D[j, a, x] for a in range(len(b)) for x in (0, 1)}
        sizes = {i: len(A) for i, A in groups.items()}
        guards = {i: len(A & protected) for i, A in groups.items()}
        small, offset, length = trim(S.bip, sizes, guards, theta[j])
        steps.append((offset, length))
        for i, A in groups.items():
            assert guards[i] <= small[i] <= sizes[i]
            keep.update(A & protected)
            keep.update(sorted(A-protected)[:small[i]-guards[i]])
        A = sorted(b[0] & keep)
        ordinary = product(A, sorted(b[1] & keep)) if S.bip else combinations(A, 2)
        for u, v in ordinary:
            edges.append((u, v, h[u] ^ h[v] ^ theta[j]))
    vertices = tuple(sorted(keep))
    loc = {v: i for i, v in enumerate(vertices)}
    E = tuple((loc[u], loc[v], w) for u, v, w in edges)
    info.update(branch="kernel", protected=len(protected), exceptional=len(S.P),
                s=S.s(), kept=len(vertices))
    return Kernel(G, info, n=len(vertices), edges=E, alpha=sum(a for a, _ in steps),
                  L=sum(b for _, b in steps), plan=(S, h, theta, vertices, steps))


def structured(S, info=None):
    """Reduce a verified description with an ordinary perfect matching."""
    if not S.valid():
        raise ValueError("edges outside the described shape")
    G = S.G
    if info is None:
        info = defaultdict(int)
    info.update(initial_s=S.s(), bipartite_form=S.bip)
    # Directly verified price labels suffice, including on tiny blocks.
    labels = prices(S)
    if labels is None:
        prepare(S)
        pack = unit_packing(S)
        info.update(units=len(pack), prepared_s=S.s())
        if len(pack) >= 5*S.s()+4:
            info.update(branch="unit intervals")
            return Kernel(G, info, solved=rich(S, pack, G.optima(), info))
        S.move(set().union(*(points(G.E, A) for A, _ in pack)))
        labels = prices(S)
        if labels is None:
            raise AssertionError("unit-free blocks did not admit xor labels")
    return compress(S, labels, info)


def reduce(n, edges, *, bipartite=None):
    """Produce either a full answer or an equivalent smaller matching problem.

    To use an explicitly supplied bipartition, build a Shape directly and
    call structured after checking existence of an ordinary perfect matching.
    """
    G = Input(n, edges)
    info = defaultdict(int)
    if perfect(G.V, G.E, G.ids) is None:
        info.update(branch="no matching")
        return Kernel(G, info, solved={})
    S, defect = describe(G, bipartite)
    info.update(defect=defect)
    if S is not None:
        return structured(S, info)
    info.update(branch="short repairs")
    # Absence of a description guarantees the repair property at (3,604).
    out, _, _ = rs.all_totals(n, G.E, cap=588)
    return Kernel(G, info, solved=out)


def main():
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", help="repository-format JSON instance")
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--solve", action="store_true", help="also run subset DP on H")
    choices.add_argument("--recover", help="JSON containing a kernel witness as matching")
    parser.add_argument("--general", action="store_true", help="use the general defect")
    args = parser.parse_args()
    with open(args.file, encoding="utf8") as f:
        J = json.load(f)
    K = reduce(J["n"], J["edges"], bipartite=False if args.general else None)
    r = J["r"]
    if args.recover:
        with open(args.recover, encoding="utf8") as f:
            answer = K.recover(r, json.load(f)["matching"])
        data = dict(status="yes", matching=answer, info=K.info)
    elif args.solve:
        table = K.table()
        data = dict(status="yes" if r in table else "no", matching=table.get(r),
                    info=K.info, spectrum=sorted(table), alpha=K.alpha, L=K.L)
    else:
        data = K.instance(r)
    print(json.dumps(data, sort_keys=True))


if __name__ == "__main__":
    main()
