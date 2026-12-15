"""Exact Matching for loopless graphs with a separate polynomial probe.

Each input edge is (u,v,color). The public entry point takes colors 0 and 1.
A nonzero Pfaffian coefficient certifies existence. A zero never rules it out.
In probe mode a remaining gap returns UNKNOWN. Exact mode branches on an
unmatched vertex when the probe is inconclusive and can take exponential time.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, count
from math import gcd, isqrt

import networkx as nx


@dataclass(frozen=True)
class Edge:
    u: int
    v: int
    value: int
    ids: tuple

    def other(self, x):
        if x == self.u:
            return self.v
        if x == self.v:
            return self.u
        raise ValueError("not incident")


def _edge(u, v, value, ids):
    return Edge(min(u, v), max(u, v), value, tuple(sorted(ids)))


def _dedup(arcs):
    kept = {}
    for e in arcs:
        kept.setdefault((e.u, e.v, e.value), e)
    return tuple(kept.values())


def _without(V, E, e):
    new = V - {e.u, e.v}
    return new, tuple(f for f in E if f.u in new and f.v in new)


def _incident(V, E):
    adj = {v: [] for v in sorted(V)}
    for e in E:
        adj[e.u].append(e)
        adj[e.v].append(e)
    return adj


def contract_paths(V, E, stats):
    """Compress odd paths whose interior vertices have degree two.

    The even-position edges form the default completion of an unused path.
    Store that cost and its edge indices at one endpoint on every alternative
    choice there. All new costs stay nonnegative and no global shift is needed.
    """
    adj = {v: [] for v in V}
    for i, e in enumerate(E):
        adj[e.u].append(i)
        adj[e.v].append(i)
    walked = set()
    removed = set()
    middle = set()
    enabled = {}
    defaults = defaultdict(list)
    for u in sorted(V):
        if len(adj[u]) == 2:
            continue
        for i in adj[u]:
            if i in walked:
                continue
            path = []
            v = u
            j = i
            while True:
                path.append(j)
                walked.add(j)
                v = E[j].other(v)
                if len(adj[v]) != 2:
                    break
                x, y = adj[v]
                j = x if j != x else y
            if v == u or len(path) == 1 or not len(path) % 2:
                continue

            def combine(steps):
                return (
                    sum(E[r].value for r in steps),
                    tuple(a for r in steps for a in E[r].ids),
                )

            removed.update(path[1:])
            for k in path:
                middle.update([E[k].u, E[k].v])
            middle.difference_update((u, v))
            enabled[i] = _edge(u, v, *combine(path[::2]))
            defaults[u].append((i, *combine(path[1::2])))
    if not enabled:
        return V, E
    arcs = []
    for k, e in enumerate(E):
        if k in removed:
            continue
        e = enabled.get(k, e)
        price = e.value
        ids = list(e.ids)
        for endpoint in [e.u, e.v]:
            for match, fee, witness in defaults.get(endpoint, ()):
                if match != k:
                    price += fee
                    ids.extend(witness)
        arcs.append(_edge(e.u, e.v, price, ids))
    stats["paths"] += len(enabled)
    stats["path_vertices"] += len(middle)
    return V - middle, _dedup(arcs)


def reduce_graph(V, E, t, stats):
    """Remove forced edges and merge the two neighbors of a degree-two site.

    Each surviving edge stores exactly the original edges to emit if chosen.
    At a vertex v with neighbors a,b the chosen external edge at a consumes
    the old pair vb, and an external edge at b consumes va. No matching can
    take both an external edge at a and one at b in this configuration.
    """
    fixed = []
    while V:
        if len(V) % 2 or t < 0:
            return None
        adj = _incident(V, E)
        simple = {v: sorted({e.other(v) for e in inc}) for v, inc in adj.items()}
        v = min(V, key=lambda x: (len(simple[x]), len(adj[x]), x))
        if not adj[v]:
            return None
        if len(adj[v]) == 1:
            f = adj[v][0]
            fixed.extend(f.ids)
            t -= f.value
            V, E = _without(V, E, f)
            stats["forced"] += 1
            continue
        if len(simple[v]) == 1:
            # Multiple costs on a forced pair. Keep the pair, erase other
            # incidences at its only neighbor, and proceed elsewhere.
            other = simple[v][0]
            kept = tuple(f for f in E if other not in (f.u, f.v) or v in (f.u, f.v))
            if len(kept) != len(E):
                E = kept
                continue
            todo = [x for x in sorted(V) if len(simple[x]) == 2]
            leaves = [
                x for x in sorted(V) if len(simple[x]) == 1 and len(simple[simple[x][0]]) > 1
            ]
            if leaves:
                x = leaves[0]
                y = simple[x][0]
                E = tuple(f for f in E if y not in (f.u, f.v) or x in (f.u, f.v))
                continue
            if not todo:
                break
            v = todo[0]
        if len(simple[v]) != 2:
            break
        a, b = simple[v]
        fill_a = [f for f in adj[v] if f.other(v) == b]
        fill_b = [f for f in adj[v] if f.other(v) == a]
        rest = V - {v, a, b}
        combined = [e for e in E if e.u in rest and e.v in rest]
        for u, fill in ((a, fill_a), (b, fill_b)):
            for f in adj[u]:
                x = f.other(u)
                if x not in rest:
                    continue
                for aux in fill:
                    combined.append(_edge(a, x, f.value + aux.value, f.ids + aux.ids))
        V, E = rest | {a}, _dedup(combined)
        stats["merged"] += 1
    return V, E, t, tuple(fixed)


def potentials(V, E, priority=None):
    """Use degree equations on a forest and one odd chord per component.

    The charge t becomes 2t-sum(p). Every reduced cost is divisible by the
    gcd of the reduced edge costs, even on a disconnected graph.
    """
    adj = _incident(V, E)
    sign = {}
    p = {}
    order = sorted(V) if priority is None else sorted(V, key=lambda x: (-priority[x], x))
    for root in order:
        if root in sign:
            continue
        sign[root] = 1
        base = {root: 0}
        queue = [root]
        z = None
        for u in queue:
            for e in adj[u]:
                v = e.other(u)
                if v not in sign:
                    sign[v] = -sign[u]
                    base[v] = 2 * e.value - base[u]
                    queue.append(v)
                elif sign[v] == sign[u] and z is None:
                    z = sign[u] * (2 * e.value - base[u] - base[v]) // 2
        for u in queue:
            p[u] = base[u] + sign[u] * (z or 0)
    return p, tuple(2 * e.value - p[e.u] - p[e.v] for e in E)


@lru_cache(maxsize=512)
def _bipartition(V, pairs):
    adj = {v: [] for v in V}
    for u, v in pairs:
        adj[u].append(v)
        adj[v].append(u)
    color = {}
    impossible = False
    for root in sorted(V):
        if root in color:
            continue
        color[root] = 0
        scan = [root]
        for u in scan:
            for v in adj[u]:
                if v not in color:
                    color[v] = 1 - color[u]
                    scan.append(v)
                elif color[v] == color[u]:
                    return None
        if 2 * sum(color[v] for v in scan) != len(scan):
            impossible = True
    if impossible:
        return False
    sides = [{}, {}]
    for v in sorted(color):
        side = sides[color[v]]
        side[v] = len(side)
    return tuple(sides)


def optimize(V, E, cost):
    """Return one minimum-cost perfect matching as a tuple of local indices."""
    if not V:
        return ()
    parts = _bipartition(frozenset(V), tuple((e.u, e.v) for e in E))
    if parts is False:
        return None
    if parts:
        from span_flow import assignment

        rows, cols = parts
        directed = [
            (rows[e.u], cols[e.v], cost[i]) if e.u in rows else (rows[e.v], cols[e.u], cost[i])
            for i, e in enumerate(E)
        ]
        result = assignment(len(rows), directed)
        return None if result is None else result.ids
    graph = nx.Graph()
    graph.add_nodes_from(sorted(V))
    for i, e in enumerate(E):
        if not graph.has_edge(e.u, e.v) or graph[e.u][e.v]["weight"] < -cost[i]:
            graph.add_edge(e.u, e.v, weight=-cost[i], i=i)
    pairs = nx.max_weight_matching(graph, maxcardinality=True)
    if 2 * len(pairs) != len(V):
        return None
    return tuple(sorted(graph[u][v]["i"] for u, v in pairs))


def val(E, matching):
    return sum(E[i].value for i in matching)


def emit(E, matching):
    return tuple(sorted(x for i in matching for x in E[i].ids))


def switches(E, M, N, t):
    """A subset sum on the alternating components of two known completions."""
    remain = set(M) ^ set(N)
    at = defaultdict(list)
    for i in remain:
        at[E[i].u].append(i)
        at[E[i].v].append(i)
    ways = {val(E, M): frozenset(M)}
    while remain and t not in ways:
        cycle = set()
        todo = [min(remain)]
        for i in todo:
            if i in cycle:
                continue
            cycle.add(i)
            for v in (E[i].u, E[i].v):
                todo.extend(j for j in at[v] if j not in cycle)
        remain -= cycle
        shift = val(E, cycle - set(M)) - val(E, cycle & set(M))
        for k, w in list(ways.items()):
            ways.setdefault(k + shift, w ^ cycle)
    return tuple(sorted(ways[t])) if t in ways else None


def strip(V, E, b, t, sense):
    """Lower bound on sense*b in the convex slice w=t, rounded up.

    Only integer comparisons are used. E must admit a perfect matching and
    t must lie between the extreme values. Return the bound, and a witness
    if any optimization encountered an original matching of weight t.
    """
    n = len(V) // 2
    scale = 2 * n * max(map(abs, b), default=0) + 1

    def get(x, y):
        match = optimize(V, E, [x * e.value + y * sense * b[i] for i, e in enumerate(E)])
        return val(E, match), sense * sum(b[i] for i in match), match

    lo, u, L = get(scale, 1)
    hi, v, H = get(-scale, 1)
    if t == lo:
        return u, L
    if t == hi:
        return v, H
    if not lo < t < hi:
        raise ValueError("target outside primary interval")
    while True:
        span = hi - lo
        k, q, Z = get(u - v, span)
        if k == t:
            return q, Z
        area = span * (q - u) - (k - lo) * (v - u)
        if area >= 0:
            return u + ((t - lo) * (v - u) + span - 1) // span, None
        if k < t:
            lo, u = k, q
        else:
            hi, v = k, q


def prime_above(bound):
    if bound < 2147483647:
        return 2147483647
    for p in count(bound + 1 + (bound & 1), 2):
        if all(p % q for q in range(3, isqrt(p) + 1, 2)):
            return p


def pfaffian(A, p):
    """Numerical Pfaffian modulo an odd prime. A is consumed."""
    n = len(A)
    if n % 2:
        return 0
    value = 1
    for i in range(0, n, 2):
        u = i + 1
        j = next((j for j in range(u, n) if A[i][j]), None)
        if j is None:
            return 0
        if j != u:
            A[j], A[u] = A[u], A[j]
            for row in A:
                row[j], row[u] = row[u], row[j]
            value = -value
        a = A[i][u]
        value = value * a % p
        inv = pow(a, -1, p)
        X, Y = A[i], A[u]
        for r in range(i + 2, n):
            if X[r] or Y[r]:
                x, y = X[r] * inv % p, Y[r] * inv % p
                for s in range(r + 1, n):
                    if X[s] or Y[s]:
                        A[r][s] = (A[r][s] - x * Y[s] + y * X[s]) % p
                        A[s][r] = (-A[r][s]) % p
    return value


@lru_cache(maxsize=512)
def interpolation(D, k, p):
    """Weights expressing coefficient k as a sum of samples at 0..D."""
    if not 0 <= k <= D:
        raise ValueError("invalid coefficient")
    # Product of (z-i), in ascending powers.
    Q = [1]
    for i in range(D + 1):
        Q = [(v - i * u) % p for v, u in zip([0] + Q, Q + [0])]
    fact = [1]
    for i in range(1, D + 1):
        fact.append(fact[-1] * i % p)
    row = []
    for i in range(D + 1):
        a = 1
        for j in range(D, k, -1):
            a = (i * a + Q[j]) % p
        denom = (-1 if (D - i) % 2 else 1) * fact[i] * fact[D - i] % p
        row.append(a * pow(denom, -1, p) % p)
    return tuple(row)


def _samples(V, E, factors, p, points, stats):
    pos = {v: i for i, v in enumerate(sorted(V))}
    lines = [(pos[e.u], pos[e.v], e.value, factors[e]) for e in E]
    exponents = {line[2] for line in lines}
    for x in points:
        A = [[0] * len(V) for _ in V]
        powers = {w: pow(x, w, p) for w in exponents}
        for a, b, w, f in lines:
            A[a][b] = (A[a][b] + f * powers[w]) % p
            A[b][a] = (-A[a][b]) % p
        stats["numeric_pfaffians"] += 1
        yield x, pfaffian(A, p)


def signed(V, E, factors, t, p, stats):
    """One coefficient, used for self-reduction and derivative tests."""
    if not V:
        return int(t == 0)
    D = sum(max((e.value for e in inc), default=0) for inc in _incident(V, E).values()) // 2
    if not 0 <= t <= D:
        return 0
    if D >= p:
        raise ValueError("field smaller than interpolation range")
    ls = interpolation(D, t, p)
    points = (i for i, a in enumerate(ls) if a)
    return sum(y * ls[x] for x, y in _samples(V, E, factors, p, points, stats)) % p


def all_coefficients(V, E, factors, upper, p, stats):
    """Interpolate every coefficient at once by modular forward differences.

    The actual maximum matching weight gives a degree bound even if individual
    coefficients vanish at the chosen factors.
    """
    if not 0 <= upper < p:
        raise ValueError("invalid interpolation degree")
    diffs = [y for _, y in _samples(V, E, factors, p, range(upper + 1), stats)]
    ans = [0] * (upper + 1)
    basis = [1]
    for j in range(upper + 1):
        # basis is the polynomial binomial(x,j) in the power basis.
        for i, c in enumerate(basis):
            ans[i] = (ans[i] + c * diffs[0]) % p
        if j < upper:
            inv = pow(j + 1, -1, p)
            basis = [(b - j * a) * inv % p for a, b in zip(basis + [0], [0] + basis)]
            diffs = [(b - a) % p for a, b in zip(diffs, diffs[1:])]
    return tuple(ans)


def recover(V, E, factors, t, p, stats):
    """Self-reduction given a nonzero specialized coefficient."""
    picked = []
    while V:
        inc = _incident(V, E)
        i = min(inc, key=lambda v: len(inc[v]))
        for e in inc[i]:
            if not factors[e] % p or e.value > t:
                continue
            W, F = _without(V, E, e)
            if signed(W, F, factors, t - e.value, p, stats):
                picked.extend(e.ids)
                t -= e.value
                V, E = W, F
                break
        else:
            raise ArithmeticError("nonzero Pfaffian did not give an edge")
    if t:
        raise ArithmeticError("incorrect recovered weight")
    return tuple(sorted(picked))


def _bezout(a, b):
    """Combine a,b into their nonnegative gcd."""
    u, v, r, s = 1, 0, 0, 1
    while b:
        q, a, b = a // b, b, a % b
        u, r = r, u - q * r
        v, s = s, v - q * s
    return (a, u, v) if a >= 0 else (-a, -u, -v)


def allowed_tags(V, E, t, b, lo, hi, first=None):
    """An integral test on two degree-reduced coordinates.

    If (g,h) has minimal positive first coordinate in the lattice generated
    by the reduced edge vectors, every vector differs from a multiple of
    (g,h) by a vertical vector. This supplies a necessary congruence for b.
    """
    if lo > hi:
        return ()
    if first is None:
        first = potentials(V, E)
    p, x = first
    aux = tuple(Edge(e.u, e.v, v, e.ids) for e, v in zip(E, b))
    q, y = potentials(V, aux)
    T = 2 * t - sum(p.values())
    g = h = 0
    for a, u in zip(x, y):
        g, j, k = _bezout(g, a)
        h = j * h + k * u
    if not g:
        if T:
            return ()
        B = gcd(*y)
        vertical = 0
    else:
        if T % g:
            return ()
        B = gcd(*(s - h * (r // g) for r, s in zip(x, y)))
        vertical = h * (T // g)
    offset = sum(q.values()) + vertical
    if not B:
        return (offset // 2,) if not offset % 2 and lo <= offset // 2 <= hi else ()
    return tuple(v for v in range(lo, hi + 1) if (2 * v - offset) % B == 0)


def charge_plans(V, E, t):
    """Several ways to assign the edge cost to its two endpoints.

    A vertex in a genuine solution picks one charge from its incident list.
    Use both the original costs and the common degree-adjusted costs. In
    each case try collecting them at either end of a spanning forest, and
    at vertices with repeated incident values.
    """
    adj = _incident(V, E)
    side = {}
    for first in sorted(V):
        if first in side:
            continue
        side[first] = 0
        component = [first]
        for x in component:
            for e in adj[x]:
                y = e.other(x)
                if y not in side:
                    side[y] = 1 - side[x]
                    component.append(y)
    p, d = potentials(V, E)
    seen = set()
    for target, values in ((t, tuple(e.value for e in E)), (2 * t - sum(p.values()), d)):
        pop = Counter((v, c) for e, c in zip(E, values) for v in (e.u, e.v))
        for j in range(4):
            pairs = []
            for e, c in zip(E, values):
                a, b = e.u, e.v
                if j < 2:
                    left = (side[a], a) < (side[b], b)
                    if j:
                        left = not left
                elif j == 2:
                    left = (pop[a, c], -a) > (pop[b, c], -b)
                else:
                    left = True
                pairs.append((c, 0) if left else (0, c))
            pairs = tuple(pairs)
            if pairs not in seen:
                seen.add(pairs)
                yield target, pairs


def _frontiers(options, t, cap):
    """Suffix count tables truncated above cap. The support is exact."""
    n = len(options)
    front = [None] * (n + 1)
    front[n] = {0: 1}
    lo = [0]
    hi = [0]
    for row in options:
        lo.append(lo[-1] + min(row))
        hi.append(hi[-1] + max(row))
    for i in reversed(range(n)):
        ways = {}
        for k, count_k in front[i + 1].items():
            for j in options[i]:
                s = k + j
                if lo[i] <= t - s <= hi[i]:
                    ways[s] = min(cap + 1, ways.get(s, 0) + count_k)
        front[i] = ways
    return front


def charge_groups(vertices, E, pairs):
    """Partition the sites into singletons and compatible pairs.

    Two prescribed local choices can use the same edge with its two charges,
    or two disjoint edges. This is necessary for any perfect matching. The
    auxiliary matching only chooses which pairs to check simultaneously.
    """
    by = {u: defaultdict(set) for u in vertices}
    shared = set()
    for e, (a, b) in zip(E, pairs):
        by[e.u][a].add(e.v)
        by[e.v][b].add(e.u)
        shared.add((e.u, e.v, a, b))
    active = [u for u in vertices if len(by[u]) > 1]
    aux = nx.Graph()
    aux.add_nodes_from(active)
    for u, v in combinations(active, 2):
        options = []
        for a, neighbors in by[u].items():
            L = neighbors - {v}
            for b, others in by[v].items():
                R = others - {u}
                if (u, v, a, b) in shared or (L and R and len(L | R) > 1):
                    options.append((a + b, ((u, a), (v, b))))
        total = len(by[u]) * len(by[v])
        if len(options) < total:
            loss = total - len(options)
            aux.add_edge(
                u, v, weight=(len(E) ** 2 * loss + total - 1) // total, options=options
            )
    groups = []
    taken = set()
    for a, b in sorted(nx.max_weight_matching(aux)):
        taken.update((a, b))
        groups.append(aux[a][b]["options"])
    for v in vertices:
        if v not in taken:
            groups.append([(c, ((v, c),)) for c in sorted(by[v])])
    return groups


def _profiles(groups, target, front):
    """Emit all compatible profiles from an untruncated root count."""
    stack = [(0, target, {})]
    while stack:
        j, k, choices = stack.pop()
        if j == len(groups):
            yield choices
            continue
        for cost, labels in groups[j]:
            if k - cost in front[j + 1]:
                stack.append((j + 1, k - cost, choices | dict(labels)))


def endpoint_filter(V, E, t, stats, cap):
    """Certify feasibility, infeasibility, or a smaller edge domain."""
    vertices = sorted(V)
    keep = set(range(len(E)))
    for target, pairs in charge_plans(V, E, t):
        groups = charge_groups(vertices, E, pairs)
        if not all(groups):
            stats["pair_cutoff"] += 1
            return "reject", None
        # Different local decisions with equal sums remain distinct.
        options = [[c for c, _ in row] for row in groups]
        front = _frontiers(options, target, cap)
        total = front[0].get(target, 0)
        stats["charge_tables"] += 1
        if not total:
            stats["charge_cutoff"] += 1
            return "reject", None
        if total <= cap:
            for profile in _profiles(groups, target, front):
                sub = tuple(
                    e for e, (a, b) in zip(E, pairs) if a == profile[e.u] and b == profile[e.v]
                )
                stats["profile_checks"] += 1
                witness = optimize(V, sub, [0] * len(sub))
                if witness is not None:
                    if val(sub, witness) != t:
                        raise ArithmeticError("wrong endpoint sum")
                    return "accept", emit(sub, witness)
            stats["profile_cutoff"] += 1
            return "reject", None
        todo = {target}
        live = {v: set() for v in vertices}
        for i, row in enumerate(groups):
            rest = set()
            for cost, labels in row:
                for u in todo:
                    if u - cost in front[i + 1]:
                        for v, a in labels:
                            live[v].add(a)
                        rest.add(u - cost)
            todo = rest
        keep = {j for j in keep if pairs[j][0] in live[E[j].u] and pairs[j][1] in live[E[j].v]}
    return "unknown", tuple(e for j, e in enumerate(E) if j in keep)


def _test_point(V, E, t, stats):
    """A first filter. Output labels are infeasible, feasible or unclassified."""
    if not V:
        return ("accept", ()) if not t else ("reject", None)
    if t < 0 or len(V) % 2:
        return "reject", None
    p, d = potentials(V, E)
    residue = 2 * t - sum(p.values())
    g = gcd(*d)
    if residue % g if g else residue:
        stats["degree_lattice"] += 1
        return "reject", None
    w = tuple(e.value for e in E)
    L = optimize(V, E, w)
    if L is None or val(E, L) > t:
        stats["minimum_cutoff"] += 1
        return "reject", None
    if val(E, L) == t:
        return "accept", L
    H = optimize(V, E, [-u for u in w])
    if val(E, H) < t:
        stats["maximum_cutoff"] += 1
        return "reject", None
    S = switches(E, L, H, t)
    if S is not None:
        stats["switches"] += 1
        return "accept", S
    return "unknown", (L, H, (p, d))


def tags(E, brackets):
    L, H, (_, d) = brackets
    w = tuple(e.value for e in E)
    seen = set()
    for seq in (w, d):
        if not seq:
            continue
        for m in range(2, max(map(abs, seq)) + 2):
            for off in (0, m // 2):
                entry = tuple((x + off) // m for x in seq)
                if max(entry) > min(entry) and entry not in seen:
                    seen.add(entry)
                    yield entry
    for basis in (set(L), set(H), set(L) ^ set(H)):
        a = tuple(int(i in basis) for i in range(len(E)))
        if a not in seen and max(a) > min(a):
            seen.add(a)
            yield a


def _project(V, E, t, b, first, stats):
    stats["projections"] += 1
    lo, S = strip(V, E, b, t, 1)
    if S is not None:
        return S, None
    neg, S = strip(V, E, b, t, -1)
    if S is not None:
        return S, None
    return None, allowed_tags(V, E, t, b, lo, -neg, first)


def _examine(V, E, t, stats, full=False):
    state, z = _test_point(V, E, t, stats)
    if state != "unknown":
        return state, z
    if full:
        for b in tags(E, z):
            S, poss = _project(V, E, t, b, z[2], stats)
            if S is not None:
                stats["projection_witness"] += 1
                return "accept", S
            if not poss:
                stats["projection_cutoff"] += 1
                return "reject", None
    return state, z


def _lower(V, E, t, bracket, p, stats):
    """Get lower bounds on the spectrum, or recover a requested witness."""
    L, H, _ = bracket
    known = {val(E, L), val(E, H)}
    for mode in (0, 1):
        factors = dict.fromkeys(E, 1) if mode == 0 else {e: i + 1 for i, e in enumerate(E)}
        values = all_coefficients(V, E, factors, val(E, H), p, stats)
        if values[t]:
            stats["nonzero"] += 1
            return recover(V, E, factors, t, p, stats), known
        known.update(i for i, amt in enumerate(values) if amt)
    return None, known


def _pf_probe(V, E, t, bracket, p, stats):
    """Try extremal edge sets, then first derivatives at the unit point."""
    L, H, _ = bracket
    for mode in (2, 3):
        base = set(L if mode == 2 else H)
        factors = {e: 1 if i in base else (i + 2) ** (mode + 1) % p for i, e in enumerate(E)}
        if signed(V, E, factors, t, p, stats):
            stats["nonzero"] += 1
            return recover(V, E, factors, t, p, stats)
    base = dict.fromkeys(E, 1)
    for e in E:
        if e.value > t:
            continue
        W, F = _without(V, E, e)
        if signed(W, F, base, t - e.value, p, stats):
            stats["derivative"] += 1
            return e.ids + recover(W, F, base, t - e.value, p, stats)
    stats["all_zero"] += 1
    return None


def _shore(V, E):
    """Find a small odd shore with every crossing covered by at most two sites.

    Any perfect matching crosses it once by parity. Candidate shores come from
    connected components after deleting at most two vertices. Only use proper
    separations. The logarithmic size limit keeps the local tables polynomial.
    """
    if len(V) < 6:
        return None
    limit = 2 * len(V).bit_length() + 1
    adj = {u: set() for u in V}
    for e in E:
        adj[e.u].add(e.v)
        adj[e.v].add(e.u)

    def parts(left):
        left = set(left)
        while left:
            first = min(left)
            left.remove(first)
            todo = [first]
            for v in todo:
                new = adj[v] & left
                left.difference_update(new)
                todo.extend(new)
            yield frozenset(todo)

    for block in parts(V):
        if len(block) % 2:
            return frozenset()
        if len(block) < 4:
            continue
        if len(block) < len(V) and len(block) - 1 <= limit:
            return block - {min(block)}
        for nsep in (1, 2):
            for sep in combinations(sorted(block), nsep):
                pieces = list(parts(block - set(sep)))
                if len(pieces) < 2:
                    continue
                for comp in sorted(pieces, key=len):
                    if len(comp) > limit:
                        break
                    # If the component is odd, only the two separator vertices
                    # can receive its exits. If even, bring one of them inside.
                    # The new exits all touch that vertex or the other one.
                    X = comp if len(comp) % 2 else comp | {sep[0]}
                    if 3 <= len(X) <= min(limit, len(block) - 3):
                        return X
    return None


def _assignment_shore(V, E, matching):
    """Find a small tight odd set in a bipartite component via an assignment.

    Contract the matched pairs and direct edges from rows to matched columns.
    A sink component after deleting pair j can send its rows only to its own
    columns or the extra column j. In the source case reverse the shores.
    """
    parts = _bipartition(frozenset(V), tuple((e.u, e.v) for e in E))
    if not parts or len(V) < 6:
        return None
    rows, cols = parts
    inv = {}
    for pos in matching:
        e = E[pos]
        inv[e.u] = e.v
        inv[e.v] = e.u
    A = nx.DiGraph()
    A.add_nodes_from(rows)
    for e in E:
        a, b = (e.u, e.v) if e.u in rows else (e.v, e.u)
        if inv[b] != a:
            A.add_edge(a, inv[b])
    limit = len(V).bit_length()
    for block in nx.weakly_connected_components(A):
        if len(block) < 3:
            continue
        for j in sorted(block):
            D = A.subgraph(block - {j})
            for T in nx.strongly_connected_components(D):
                if len(T) > limit or len(T) >= len(block) - 1:
                    continue
                # Every row in T stays within the larger column set, or
                # every column in T stays within the larger row set.
                if all(v in T for u in T for v in D[u]):
                    return frozenset(T | {inv[u] for u in T} | {inv[j]})
                if all(v in T for u in T for v in D.pred[u]):
                    return frozenset(T | {inv[u] for u in T} | {j})
    return None


def _exposed_shore(V, E):
    """Search for a small shore crossed once, including large edge boundaries.

    In G-u find all vertices that can be exposed by a maximum matching.
    Try their connected components. Verify every contraction with an
    independent ordinary optimization of the number of crossing edges.
    """
    if len(V) < 6:
        return None
    G = nx.Graph()
    G.add_nodes_from(sorted(V))
    G.add_edges_from((e.u, e.v) for e in E)
    if nx.is_bipartite(G):
        # For a bipartite G, all exposed vertices within the affected
        # connected component lie on the same side.
        return None
    limit = min(len(V) - 3, 2 * len(V).bit_length() + 1)
    for u in sorted(V, key=lambda v: (-G.degree(v), v)):
        D = set()
        for v in V - {u}:
            H = G.subgraph(V - {u, v})
            if 2 * len(nx.max_weight_matching(H, maxcardinality=True)) == len(H):
                D.add(v)
        if len(D) == len(V) - 1 and len(D) > limit:
            continue
        for comp in nx.connected_components(G.subgraph(D)):
            if 3 <= len(comp) <= limit and len(comp) % 2:
                cost = [-int((e.u in comp) != (e.v in comp)) for e in E]
                test = optimize(V, E, cost)
                if test is not None and sum(cost[i] for i in test) == -1:
                    return frozenset(comp)
    return None


def _shrink(V, E, X):
    """Replace a one-crossing shore by a vertex and all possible entry prices."""
    marker = min(X)
    inside = _incident(X, tuple(e for e in E if e.u in X and e.v in X))

    @lru_cache(None)
    def sums(U):
        if not U:
            return {0: ()}
        x = min(U)
        out = {}
        for e in inside[x]:
            y = e.other(x)
            if y in U:
                for t, m in sums(U - {x, y}).items():
                    out.setdefault(t + e.value, m + e.ids)
        return out

    arcs = []
    for e in E:
        if e.u in X and e.v in X:
            continue
        if e.u not in X and e.v not in X:
            arcs.append(e)
            continue
        u, v = (e.u, e.v) if e.u in X else (e.v, e.u)
        for t, m in sums(X - {u}).items():
            arcs.append(_edge(marker, v, t + e.value, m + e.ids))
    sums.cache_clear()
    return (V - X) | {marker}, _dedup(arcs)


def price_bound(V, E, pot, parts=None):
    """An upper bound on all costs, with no limit on the number of prices.

    A normalized edge pays twice its price less two endpoint potentials.
    Charge each distinct signed value with the number of disjoint edges it
    can occupy, bounded by the cardinalities of its incident vertex sets.
    Return a bit set and the signed origin of bit zero, in doubled units.
    """
    p, values = pot
    touched = defaultdict(set)
    for e, a in zip(E, values):
        if a:
            touched[a].update((e.u, e.v))
    low = sum(p.values())
    bits = 1
    left = set(parts[0]) if parts else None
    for a, sites in sorted(touched.items()):
        if left is None:
            cap = len(sites) // 2
        else:
            k = len(sites & left)
            cap = min(k, len(sites) - k)
        low += min(0, a * cap)
        batch = 1
        while cap:
            copies = min(cap, batch)
            bits |= bits << (copies * abs(a))
            cap -= copies
            batch *= 2
    return bits, low


def blue_switches(V, E, parts, t, stats):
    """Start from a zero-cost assignment and pack disjoint positive cycles.

    Each round finds a shortest directed cycle through a chosen row, if one
    exists, on the remaining contracted rows. An edge gives one choice of a
    strict positive price. All cycles constructed can be toggled independently.
    """
    from span_flow import matching

    rows, cols = parts
    zero = defaultdict(dict)
    positive = []
    for j, e in enumerate(E):
        a, b = (e.u, e.v) if e.u in rows else (e.v, e.u)
        if e.value == 0:
            zero[a][b] = j
        else:
            positive.append((a, b, j))
    base, inverse = matching(sorted(rows), zero)
    if len(base) != len(rows):
        return None
    M = {u: zero[u][v] for u, v in base.items()}
    if t == 0:
        return tuple(sorted(M.values()))
    arcs = {u: {} for u in rows}
    for u, b, j in positive:
        arcs[u].setdefault(inverse[b], j)
    rest = set(rows)
    other = dict(M)
    while rest:
        start = min(rest, key=lambda x: (-len(arcs[x]), x))
        parent = {start: None}
        queue = [start]
        end = None
        for u in queue:
            if start in arcs[u]:
                end = u
                break
            for v in arcs[u]:
                if v in rest and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if end is None:
            rest.remove(start)
            continue
        stats["packed_cycles"] += 1
        u, v = end, start
        while True:
            other[u] = arcs[u][v]
            rest.remove(u)
            if u == start:
                break
            u, v = parent[u], u
    return switches(E, tuple(M.values()), tuple(other.values()), t)


def price_probe(V, E, t, stats):
    """Certified outer sumset and independently realizable inner sumset."""
    parts = _bipartition(frozenset(V), tuple((e.u, e.v) for e in E))
    degree = Counter(v for e in E for v in (e.u, e.v))
    pot = potentials(V, E, priority=degree)
    allowed, origin = price_bound(V, E, pot, parts)
    pos = 2 * t - origin
    stats["price_bounds"] += 1
    if pos < 0 or not ((allowed >> pos) & 1):
        stats["price_bound_cutoff"] += 1
        return "reject", None
    if parts:
        W = blue_switches(V, E, parts, t, stats)
        if W is not None:
            stats["packed_witness"] += 1
            return "accept", emit(E, W)
    return "unknown", None


def _walk_changes(V, E, base, prices, stats):
    """Possible signed gains from closed walks with a bound on total length.

    Return a bit mask and its origin. The price of a step is the difference
    between two edge prices. Each collection arising from a matching uses at
    most len(base) steps, so no truncation is needed.
    """
    stats["change_tables"] += 1
    m = len(base)
    origin = m * (max(prices) - min(prices))
    selected = set(base)
    mate = {}
    for j in base:
        e = E[j]
        mate[e.u] = e.v, prices[j]
        mate[e.v] = e.u, prices[j]
    arcs = {v: set() for v in V}
    for j, e in enumerate(E):
        if j not in selected:
            for u, v in ((e.u, e.v), (e.v, e.u)):
                y, paid = mate[v]
                arcs[u].add((y, prices[j] - paid))

    def shift(bits, d):
        return bits << d if d >= 0 else bits >> -d

    unit = 1 << origin
    closed = [0] * (m + 1)
    for root in V:
        walk = {root: unit}
        for length in range(1, m + 1):
            nxt = {}
            for x, bits in walk.items():
                for y, g in arcs[x]:
                    nxt[y] = nxt.get(y, 0) | shift(bits, g)
            if not nxt:
                break
            closed[length] |= nxt.get(root, 0)
            walk = nxt

    first = unit
    steps = []
    sums = [unit]
    for length in range(1, m + 1):
        add = closed[length] & ~first
        first |= add
        while add:
            low = add & -add
            steps.append((length, low.bit_length() - 1 - origin))
            add -= low
        bits = sums[-1]
        for i, g in steps:
            bits |= shift(sums[length - i], g)
        sums.append(bits)
    return sums[-1], origin


def centered_layers(V, E, t, pot, stats):
    """Project after a potential change and test each possible signed total.

    A choice of graph-wide modulus can have nontrivial consequences even when
    every original edge is red or blue. Use only a necessary test for each
    projected total. A positive witness must match the original cost.
    """
    p, values = pot
    if any(x % 2 for x in values) or sum(p.values()) % 2:
        return "unknown", None
    raw = tuple(x // 2 for x in values)
    target = t - sum(p.values()) // 2
    mod = max(map(abs, raw), default=0)
    if mod < 2:
        return "unknown", None
    centered = tuple((x + mod // 2) % mod - mod // 2 for x in raw)
    low = optimize(V, E, centered)
    high = optimize(V, E, [-x for x in centered])
    if low is None or high is None:
        return "reject", None
    S = switches(E, low, high, t)
    if S is not None:
        stats["centered_witness"] += 1
        return "accept", emit(E, S)
    lo = sum(centered[i] for i in low)
    hi = sum(centered[i] for i in high)
    layers = set(range(lo + (target - lo) % mod, hi + 1, mod))
    stats["centered_layers"] += len(layers)
    for M, c in ((low, lo), (high, hi)):
        if not layers:
            break
        if layers & {lo, hi}:
            # A surviving layer already has an actual projected witness.
            return "unknown", None
        bits, origin = _walk_changes(V, E, M, centered, stats)
        layers = {s for s in layers if s - c + origin >= 0 and (bits >> (s - c + origin)) & 1}
    if not layers:
        stats["centered_cutoff"] += 1
        return "reject", None
    return "unknown", None


def _mod_image(V, E, t, modulus):
    P = _dedup(_edge(e.u, e.v, e.value % modulus, e.ids) for e in E)
    L = optimize(V, P, [e.value for e in P])
    if L is None:
        return P, range(0), 0
    H = optimize(V, P, [-e.value for e in P])
    lo, hi = val(P, L), val(P, H)
    return P, range(lo + (t - lo) % modulus, hi + 1, modulus), hi - lo


def _residue_proof(V, E, t, stats, known=()):
    """Test all moduli up to the largest price, including multi-level tests.

    The caller can supply separately certified attainable totals. If one
    already has the required residue, that modulus cannot disprove existence.
    No matching found in a projection is assumed to lift to the target.
    """

    def rejected(P, r):
        stats["residue_layers"] += 1
        # Only the rejection side is used. No nested modular calls.
        state, _ = _gaps(V, P, r, 0, stats, False, True, False, False)
        return state == "reject"

    G, target = E, t
    while True:
        peak = max((e.value for e in G), default=0)
        choices = []
        for mod in range(2, peak + 1):
            if G is E and any((x - target) % mod == 0 for x in known):
                stats["covered_residues"] += 1
                continue
            P, levels, span = _mod_image(V, G, target, mod)
            if not levels:
                stats["empty_residue_interval"] += 1
                return True
            active = {e.value for e in P}
            # Prefer fewer levels, then a smaller price alphabet.
            key = len(levels), len(active), span, -mod
            choices.append((key, P, levels))
        if not choices:
            return False
        for key, P, levels in sorted(choices):
            if len(levels) == 1:
                stats["forced_layers"] += 1
            if all(rejected(P, r) for r in levels):
                stats["residue_cutoff"] += 1
                return True
        # Follow a single chain of singleton tests. After any projection
        # the maximum edge cost is strictly smaller. There is no tree here.
        _, image, levels = min(choices)
        if len(levels) != 1:
            return False
        G, target = image, levels[0]


def common_tags(V, E, t, bracket, stats):
    """Use the same auxiliary total at every pinned edge.

    For a tag b and an integer j, put edge i in G_j only if pinning i
    still allows the joint pair (t,j). A genuine solution must belong to
    one whole G_j. Cuts in distinct G_j may use different arguments.
    """
    pins = []
    keep = set()
    for i, e in enumerate(E):
        W, F = _without(V, E, e)
        state, sub = _test_point(W, F, t - e.value, stats)
        if state == "accept":
            stats["pinned_witness"] += 1
            return "accept", e.ids + emit(F, sub)
        if state == "unknown":
            pins.append((i, W, F, sub[2]))
            keep.add(i)
    if len(keep) < len(E):
        return "unknown", tuple(E[i] for i in sorted(keep))
    position = {e: i for i, e in enumerate(E)}
    for b in tags(E, bracket):
        match, poss = _project(V, E, t, b, bracket[2], stats)
        if match is not None:
            stats["projection_witness"] += 1
            return "accept", emit(E, match)
        if not poss:
            stats["projection_cutoff"] += 1
            return "reject", None
        groups = {k: [] for k in poss}
        for i, W, F, P in pins:
            e = E[i]
            aux = tuple(b[position[x]] for x in F)
            M, possible = _project(W, F, t - e.value, aux, P, stats)
            if M is not None:
                stats["pinned_witness"] += 1
                return "accept", e.ids + emit(F, M)
            for val0 in possible:
                j = val0 + b[i]
                if j in groups:
                    groups[j].append(i)
        if any(len(indices) == len(E) for indices in groups.values()):
            continue
        keep = set()
        for j, indices in groups.items():
            if 2 * len(indices) < len(V):
                continue
            stats["tag_cells"] += 1
            subedges = tuple(E[k] for k in indices)
            state, ans = _test_point(V, subedges, t, stats)
            if state == "reject":
                continue
            if state == "accept":
                return "accept", emit(subedges, ans)
            aux = tuple(b[k] for k in indices)
            hit, allow = _project(V, subedges, t, aux, ans[2], stats)
            if hit is not None:
                return "accept", emit(subedges, hit)
            if j not in allow:
                continue
            chk, smaller = endpoint_filter(V, subedges, t, stats, (len(V) + 1) ** 2)
            if chk == "reject":
                continue
            if chk == "accept":
                return "accept", smaller
            keep.update(position[f] for f in smaller)
        if not keep:
            stats["tag_cell_cutoff"] += 1
            return "reject", None
        if len(keep) < len(E):
            stats["tag_cell_discarded"] += len(E) - len(keep)
            return "unknown", tuple(E[k] for k in sorted(keep))
    return "unknown", E


def _records(bits, stride):
    # Split large integers before iterating their set bits.
    stack = [(bits, 0)]
    while stack:
        n, base = stack.pop()
        if n.bit_length() > 4096:
            mid = n.bit_length() // 2
            stack.append((n >> mid, base + mid))
            stack.append((n & ((1 << mid) - 1), base))
            continue
        while n:
            bit = n & -n
            yield divmod(base + bit.bit_length() - 1, stride)
            n -= bit


def closed_walk_filter(V, E, t, base, stats):
    """Keep all possible changed edges after dropping disjointness.

    Relative to base, a change follows directed walks alternating candidate and
    reference edges. We budget the number of changes, the weight put in and
    the weight taken out. Repeating a reference edge is allowed only in this
    relaxation. One bit represents an ordered pair (put in, taken out).
    """
    stats["walk_tests"] += 1
    m = len(base)
    original = val(E, base)
    delta = t - original
    if delta == 0:
        return E
    matched = set(base)
    mate = {}
    for i in base:
        e = E[i]
        mate[e.u] = e.v, e.value
        mate[e.v] = e.u, e.value
    # Want 0 <= a <= t, 0 <= b <= original. Padding prevents wrap from
    # an over-budget b into the next value of a.
    stride = 2 * original + 1
    valid = ((1 << (original + 1)) - 1) * (
        ((1 << ((t + 1) * stride)) - 1) // ((1 << stride) - 1)
    )
    outgoing = defaultdict(list)
    incoming = defaultdict(list)
    for i, e in enumerate(E):
        if i in matched or e.value > t:
            continue
        for u, v in ((e.u, e.v), (e.v, e.u)):
            y, cost = mate[v]
            step = stride * e.value + cost
            outgoing[u].append((y, step))
            incoming[y].append((u, step, i))

    by_edge = defaultdict(lambda: [0] * (m + 1))
    cycles = [0] * (m + 1)
    for root, ends in incoming.items():
        frontier = {root: 1}
        for length in range(1, m + 1):
            if not frontier:
                break
            for x, step, i in ends:
                if x in frontier:
                    closed = (frontier[x] << step) & valid
                    if closed:
                        by_edge[i][length] |= closed
                        cycles[length] |= closed
            if length == m:
                break
            nxt = {}
            for x, amounts in frontier.items():
                for y, step in outgoing[x]:
                    a = (amounts << step) & valid
                    if a:
                        nxt[y] = nxt.get(y, 0) | a
            frontier = nxt

    # For the unrestricted remainder a shortest realization of each
    # amount pair suffices. It leaves at least as much length for the rest.
    atoms = []
    seen = 1
    for length, bits in enumerate(cycles):
        for a, b in _records(bits & ~seen, stride):
            atoms.append((length, a * stride + b))
        seen |= bits
    bags = [1]
    light = [{0: 0}]
    for length in range(1, m + 1):
        bset = bags[-1]
        for size, step in atoms:
            if size > length:
                break
            bset |= bags[length - size] << step
        bset &= valid
        best = light[-1].copy()
        for a, b in _records(bset & ~bags[-1], stride):
            best[a - b] = min(best.get(a - b, original + 1), b)
        bags.append(bset)
        light.append(best)
    if delta not in light[-1]:
        stats["walk_cutoff"] += 1
        return None

    good = set(matched)
    for i, options in by_edge.items():
        for length, bits in enumerate(options):
            cost = light[m - length]
            if any(
                cost.get(delta - (a - b), original + 1) + b <= original
                for a, b in _records(bits, stride)
            ):
                good.add(i)
                break
    if good == matched:
        stats["walk_cutoff"] += 1
        return None
    return tuple(e for i, e in enumerate(E) if i in good)


def _unfold(E, groups, witness, target):
    """Pick one original option per chosen representative at the requested sum."""
    table = {0: ()}
    for i in witness:
        out = {}
        for prefix, partial in table.items():
            for j in groups[i]:
                z = prefix + E[j].value
                if z <= target:
                    out.setdefault(z, partial + (j,))
        table = out
        if not table:
            return None
    if target in table:
        return emit(E, table[target])
    return None


def cheaper_options(V, E, t, p, stats, probes=True, deep=True):
    """Coalesce same-endpoint prices downward, one common graph per stage.

    Keep an explicit upper set of target totals. At any stage all totals in
    this set refer to the very same reduced graph. The underlying tests
    cannot start a second sequence. This bounds their total number by a
    polynomial without fixing the number of stages in advance.
    """
    groups = {j: (j,) for j in range(len(E))}
    levels = {t}
    while True:
        costs = defaultdict(list)
        for i in groups:
            e = E[i]
            costs[e.u, e.v].append(e.value)
        differences = {
            abs(x - y)
            for row in costs.values()
            for x, y in combinations(row, 2)
            if abs(x - y) > 1
        }
        if not differences:
            return "unknown", None
        best = None
        # Prefer the collapse minimizing the largest remaining price.
        for step in sorted(differences):
            bins = defaultdict(list)
            for i in groups:
                e = E[i]
                bins[e.u, e.v, e.value % step].append(i)
            reps = {min(bucket, key=lambda x: E[x].value): bucket for bucket in bins.values()}
            key = (max(E[i].value for i in reps), len(reps), -step)
            if best is None or key < best[0]:
                best = key, step, reps
        _, step, reps = best
        if len(reps) >= len(groups):
            raise ArithmeticError("nondecreasing option count")
        stats["price_stages"] += 1
        groups = {i: tuple(j for k in bucket for j in groups[k]) for i, bucket in reps.items()}
        F = tuple(_edge(E[i].u, E[i].v, E[i].value, (i,)) for i in groups)
        lo = optimize(V, F, [e.value for e in F])
        if lo is None:
            return "reject", None
        hi = optimize(V, F, [-e.value for e in F])
        a, b = val(F, lo), val(F, hi)
        candidates = set()
        for y in levels:
            candidates.update(range(a + (y - a) % step, min(b, y) + 1, step))
        levels = set()
        for k in sorted(candidates, reverse=True):
            stats["price_checks"] += 1
            status, item = _gaps(V, F, k, p, stats, probes, deep, True, False)
            if status == "reject":
                continue
            if status == "accept":
                lifted = _unfold(E, groups, item, t)
                if lifted is not None:
                    stats["price_lift"] += 1
                    return "accept", lifted
            # One unliftable representative cannot rule out a whole total.
            levels.add(k)
        if not levels:
            stats["price_cutoff"] += 1
            return "reject", None


def _gaps(V, E, t, p, stats, probes=True, deep=True, residues=True, options=True):
    """Eliminate edges that cannot contribute to the target, rechecking to closure."""
    fixed = ()
    while True:
        V, E = contract_paths(V, E, stats)
        node = reduce_graph(V, E, t, stats)
        if node is None:
            return "reject", None
        V, E, t, pins = node
        fixed += pins
        if V and residues and probes:
            state, witness = price_probe(V, E, t, stats)
            if state == "reject":
                return "reject", None
            if state == "accept":
                return "accept", fixed + witness
        status, r = _test_point(V, E, t, stats)
        if status == "reject":
            return status, None
        if status == "accept":
            return status, fixed + emit(E, r)
        X = _shore(V, E)
        if X is None:
            X = _assignment_shore(V, E, r[0])
            if X is not None:
                stats["assignment_shores"] += 1
        if X is not None:
            if not X:
                return "reject", None
            V, E = _shrink(V, E, X)
            stats["shrunk_shores"] += 1
            continue
        feedback, sub = endpoint_filter(V, E, t, stats, (len(V) + 1) ** 2)
        if feedback == "reject":
            return "reject", None
        if feedback == "accept":
            return "accept", fixed + sub
        if len(sub) < len(E):
            stats["charge_discarded"] += len(E) - len(sub)
            E = sub
            continue
        if residues:
            status, proof = centered_layers(V, E, t, r[2], stats)
            if status == "reject":
                return "reject", None
            if status == "accept":
                return "accept", fixed + proof
        if probes and residues:
            from agreement import filter_choices

            sides = _bipartition(frozenset(V), tuple((e.u, e.v) for e in E))
            state, wit = filter_choices(V, E, t, r[2], sides, 6, stats)
            if state == "accept":
                return state, fixed + emit(E, wit)
            if state == "reject":
                return state, None
        known = {val(E, r[0]), val(E, r[1])}
        if probes:
            answer, known = _lower(V, E, t, r, p, stats)
            if answer is not None:
                return "accept", fixed + answer
        if options:
            status, proof = cheaper_options(V, E, t, p, stats, probes, deep)
            if status == "reject":
                return "reject", None
            if status == "accept":
                return "accept", fixed + proof
        if residues and _residue_proof(V, E, t, stats, known):
            return "reject", None
        filtered = closed_walk_filter(V, E, t, r[0], stats)
        if filtered is not None and len(filtered) == len(E):
            filtered = closed_walk_filter(V, E, t, r[1], stats)
        if filtered is None:
            return "reject", None
        if len(filtered) < len(E):
            stats["walk_discarded"] += len(E) - len(filtered)
            E = filtered
            continue
        if probes and residues and options:
            # Recheck only certificates in this residual graph. The
            # standalone solver can instead certify the raw input.
            import learned_cuts

            order = {u: j for j, u in enumerate(sorted(V))}
            query = dict(n=len(V), r=t, edges=[(order[e.u], order[e.v], e.value) for e in E])
            result = learned_cuts.solve(
                query,
                bounded=True,
                rounds=min(32, len(V) + 1),
                width=min(4096, (len(V) + 1) ** 2),
            )
            stats["cut_trials"] += result["stats"]["trials"]
            if result["verdict"] != "unknown":
                if not learned_cuts.verify(query, result):
                    raise ArithmeticError("invalid cut certificate")
                stats["cut_" + result["verdict"]] += 1
                if result["verdict"] == "no":
                    return "reject", None
                return "accept", fixed + emit(E, result["witness"])
        if probes:
            cert = _pf_probe(V, E, t, r, p, stats)
            if cert is not None:
                return "accept", fixed + cert
        X = _exposed_shore(V, E)
        if X is not None:
            V, E = _shrink(V, E, X)
            stats["exposed_shores"] += 1
            continue
        if deep:
            state, feedback = common_tags(V, E, t, r, stats)
            if state == "accept":
                return "accept", fixed + feedback
            if state == "reject":
                return "reject", None
            if len(feedback) < len(E):
                stats["discarded"] += len(E) - len(feedback)
                E = feedback
                continue
        for b in tags(E, r):
            S, poss = _project(V, E, t, b, r[2], stats)
            if S is not None:
                stats["projection_witness"] += 1
                return "accept", fixed + emit(E, S)
            if not poss:
                stats["projection_cutoff"] += 1
                return "reject", None
        keep = []
        for e in E:
            W, F = _without(V, E, e)
            state, sub = _examine(W, F, t - e.value, stats, deep)
            if state == "accept":
                stats["pinned_witness"] += 1
                return "accept", fixed + e.ids + emit(F, sub)
            if state == "unknown":
                keep.append(e)
        if len(keep) == len(E):
            return "unknown", (V, E, t, fixed)
        stats["discarded"] += len(E) - len(keep)
        E = tuple(keep)


def _search(n, edges, t, p, stats, exact, probes, deep):
    V = frozenset(range(n))
    E = _dedup(_edge(a, b, d, (i,)) for i, (a, b, d) in enumerate(edges))
    pending = [(V, E, t, ())]
    while pending:
        V, E, t, past = pending.pop()
        stats["nodes"] += 1
        decision, z = _gaps(V, E, t, p, stats, probes, deep)
        if decision == "accept":
            return tuple(sorted(past + z))
        if decision == "unknown":
            if not exact:
                return "unknown"
            V, E, t, pins = z
            adj = _incident(V, E)
            u = min(adj, key=lambda i: len(adj[i]))
            stats["splits"] += 1
            for e in adj[u]:
                W, F = _without(V, E, e)
                pending.append((W, F, t - e.value, past + pins + e.ids))
    return None


def solve(instance, *, exact=True, probes=True, deep=True):
    """Return yes and an input-edge witness, no, or unknown in probe mode.

    The deterministic polynomial probe is conclusive on some inputs.
    With exact=True, branching completes the decision on all inputs.
    """
    if not isinstance(instance, dict) or set(instance) != {"n", "r", "edges"}:
        raise ValueError("expected n, r and edges")
    n, t = instance["n"], instance["r"]
    if type(n) is not int or n < 0 or type(t) is not int:
        raise ValueError("expected a nonnegative graph size and integer target")
    if not isinstance(instance["edges"], (list, tuple)) or any(
        not isinstance(e, (list, tuple)) or len(e) != 3 for e in instance["edges"]
    ):
        raise ValueError("expected a list of triples")
    E = tuple(tuple(e) for e in instance["edges"])
    for u, v, w in E:
        if (
            any(type(x) is not int for x in (u, v, w))
            or u == v
            or min(u, v) < 0
            or max(u, v) >= n
            or w not in (0, 1)
        ):
            raise ValueError("expected two distinct in-range endpoints and a red bit")
    stats = Counter()
    if n % 2 or t < 0 or t > n // 2 or n > 2 * len(E):
        result = None
    else:
        p = prime_above(n * n + len(E) + 1)
        result = _search(n, E, t, p, stats, exact, probes, deep)
    verdict = "unknown" if result == "unknown" else "no" if result is None else "yes"
    if verdict == "yes":
        if (
            sorted(x for j in result for x in E[j][:2]) != list(range(n))
            or sum(E[j][2] for j in result) != t
        ):
            raise ArithmeticError("witness failed verification on the original input")
    return {
        "verdict": verdict,
        "witness": list(result) if verdict == "yes" else None,
        "stats": dict(stats),
    }


def main():
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("--probe", action="store_true", help="stop before any branching")
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.instance.read_text()), exact=not args.probe)))


if __name__ == "__main__":
    main()
