"""A deterministic screen for bipartite exact matching. See spread.md.

A 'hit' answer is NOT a negative decision. Every target matching must omit
some edge of result.hit, a subset of the displayed minimum matching. Both
sides are indexed by 0,...,n-1. Parallel edges are allowed. A negative
offset, absent reference matching, and an empty residual obstruction give
'no'. The horizon is the target minus the optimum, not the absolute cost.
"""
from dataclasses import dataclass
from heapq import heappop, heappush
from itertools import combinations, islice

import networkx as nx

from mod3 import _matching
from reroute import select

Edge = tuple[int, int, int]
Cycle = tuple[Edge, ...]  # reduced arcs, target column renamed by the reference


@dataclass(frozen=True)
class Screen:
    status: str
    minimum: tuple[Edge, ...] | None
    witness: tuple[Edge, ...] | None = None
    hit: tuple[Edge, ...] = ()
    generators: tuple[int, ...] = ()


def _reference(n, edges):
    """Minimum perfect matching, reduced arcs and inverse arc dictionary."""
    g = nx.Graph()
    g.add_nodes_from(range(2*n))
    for i, j, w in edges:
        if not g.has_edge(i, n+j):
            g.add_edge(i, n+j, score=-w)  # sorted input
    ref = nx.max_weight_matching(g, maxcardinality=True, weight="score")
    if len(ref) != n:
        return None
    base = tuple(sorted((min(u, v), max(u, v)-n, -g[u][v]["score"]) for u, v in ref))
    inverse = {j: i for i, j, _ in base}
    raw = {(i, inverse[j], w-base[i][2]): (i, j, w) for i, j, w in edges}
    # Shortest paths from an added zero-cost source. Optimality excludes
    # a negative cycle. Every reference loop has reduced cost zero.
    p = [0]*n
    for _ in range(n):
        changed = False
        for i, j, cost in raw:
            if p[j] > p[i]+cost:
                p[j] = p[i]+cost
                changed = True
        if not changed:
            break
    lifted = {(i, j, c+p[i]-p[j]): e for (i, j, c), e in raw.items()}
    assert all(c >= 0 for _, _, c in lifted)
    return base, lifted


def _shortest(n, arcs, blocked, length, d):
    """Shortest closed walk of positive cost d. Charge lengths at arc tails."""
    adj = [[] for _ in range(n)]
    for i, j, c in arcs:
        if c <= d and i not in blocked and j not in blocked and (i != j or c):
            adj[i].append((j, c))
    best = walk = None
    for start in range(n):
        if not adj[start]:
            continue
        dist = {(start, 0): 0}
        prev = {}
        queue = [(0, start, 0)]
        while queue:
            score, i, t = heappop(queue)
            if best is not None and score >= best:
                break
            if score != dist[i, t]:
                continue
            if i == start and t == d:
                best, rev = score, []
                while (i, t) != (start, 0):
                    a, b = prev[i, t]
                    rev.append((a, i, t-b))
                    i, t = a, b
                walk = tuple(reversed(rev))
                break
            q = score + length[i]
            for j, c in adj[i]:
                state = j, t+c
                if t+c <= d and q < dist.get(state, q+1):
                    dist[state] = q
                    prev[state] = i, t
                    heappush(queue, (q, j, t+c))
    return best, walk


def _parts(cycle):
    """Positive arcs and the intervening zero-cost paths, including singletons."""
    start = next(i for i, e in enumerate(cycle) if e[2])
    chosen, paths = [], []
    for e in cycle[start:] + cycle[:start]:
        if e[2]:
            chosen.append(e)
            paths.append([])
        paths[-1].append(e[1])
    return tuple(chosen), paths


def _cut(n, arcs, blocked, left, right):
    g = nx.DiGraph()
    for i in range(n):
        if i not in blocked:
            g.add_edge(2*i, 2*i+1, capacity=1)
    for u, v, cost in arcs:
        if not cost and u != v and u not in blocked and v not in blocked:
            g.add_edge(2*u+1, 2*v, capacity=n+1)
    for i in left:
        g.add_edge(-1, 2*i, capacity=n+1)
    for j in right:
        g.add_edge(2*j+1, -2, capacity=n+1)
    value, (src, dst) = nx.minimum_cut(g, -1, -2)
    cut = {i for i in range(n) if 2*i in src and 2*i+1 in dst}
    assert value == len(cut) > 0
    return cut


def _round(n, arcs, blocked, w, d, scale, k):
    """Hit every cost-d cycle. w has total mass F, threshold F/scale."""
    total = sum(w)
    changed = set()
    while True:
        value, cycle = _shortest(n, arcs, blocked | changed, w, d)
        if cycle is None:
            return changed
        assert value*scale >= total
        # Delete a heavy vertex only if needed. The total bound uses the
        # original mass, fixed throughout this call.
        heavy = [i for i, _, _ in cycle if 8*k*scale*w[i] >= total]
        if heavy:
            changed.add(max(heavy, key=lambda i: w[i]))
            continue
        paths = _parts(cycle)[1]
        p = max(paths, key=lambda path: sum(w[i] for i in path))

        def prefix(order):
            seen, mass = [], 0
            for i in order:
                seen.append(i)
                mass += w[i]
                if 4*k*scale*mass >= total:
                    return seen
            raise AssertionError("the longest path was too short")

        left, right = prefix(p), prefix(reversed(p))
        assert set(left).isdisjoint(right)
        cut = _cut(n, arcs, blocked | changed, left, right)
        assert len(cut) <= 4*k*scale
        changed |= cut


def _batch(n, arcs, blocked, d, scale, k, full=False):
    """Keep repetitions. Return full cycles or just their positive arcs."""
    w = [1]*n
    samples = []
    for _ in range(scale*n.bit_length()):
        value, cycle = _shortest(n, arcs, blocked, w, d)
        if cycle is None:
            return (), set()
        assert len({i for i, _, _ in cycle}) == len(cycle)
        if scale*value >= sum(w):
            return (), _round(n, arcs, blocked, w, d, scale, k)
        samples.append(cycle if full else _parts(cycle)[0])
        for i, _, _ in cycle:
            w[i] *= 2
    return tuple(samples), set()


def _complete(n, lifted, batches):
    """Keep the chosen positive arcs, match everything else with zero arcs."""
    marked = [e for group in batches for e in group]
    rows, cols = {i for i, _, _ in marked}, {j for _, j, _ in marked}
    if len(rows) != len(marked) or len(cols) != len(marked):
        return None
    zero = {(i, j): e for (i, j, z), e in lifted.items()
            if not z and i not in rows and j not in cols}
    allowed = sorted(set(zero) | {(i, j) for i, j, _ in marked})
    perm = _matching(n, allowed)
    if perm is None:
        return None
    result = [lifted[e] for e in marked]
    result.extend(zero[i, j] for i, j in enumerate(perm) if i not in rows)
    return tuple(sorted(result))


def _choices(groups):
    """Lazy Cartesian product, without buffering an entire combination pool."""
    stack, picks = [combinations(*groups[0])], []
    while stack:
        block = next(stack[-1], None)
        if block is None:
            stack.pop()
            if picks:
                picks.pop()
        elif len(stack) == len(groups):
            yield [item for part in picks+[block] for item in part]
        else:
            picks.append(block)
            stack.append(combinations(*groups[len(stack)]))


def _trial(n, lifted, k, scale):
    blocked, sample = set(), {}
    sums = {0: ()}
    for d in range(1, k+1):
        if d in sums:
            continue
        if d == k:
            # A single cycle already gives a witness, even at a small scale.
            _, cycle = _shortest(n, lifted, blocked, [1]*n, k)
            if cycle:
                result = _complete(n, lifted, [_parts(cycle)[0]])
                assert result is not None
                return result, set(), ()
            break
        batch, add = _batch(n, lifted, blocked, d, scale, k, full=True)
        blocked |= add
        if not batch:
            continue
        sample[d] = tuple(_parts(cycle) for cycle in batch)
        for x in range(d, k+1):
            if x-d in sums:
                sums.setdefault(x, sums[x-d]+(d,))
        if k in sums:
            # Ordering is irrelevant. Reusing a positive arc is impossible.
            choices = []
            for h in sorted(set(sums[k])):
                m = sums[k].count(h)
                available = sorted({item[0] for item in sample[h]})
                if m > len(available):
                    return None
                choices.append((available, m))
            # A bounded shortcut. Never enumerate an unbounded product.
            for pick in islice(_choices(choices), 64):
                result = _complete(n, lifted, pick)
                if result is not None:
                    return result, set(), ()
            # Keep the uniform distribution on the original lists.
            groups = [sample[h] for h in sums[k]]
            packets = [[paths for _, paths in group] for group in groups]
            arcs = [(i, j) for i, j, z in lifted if not z]
            indices = select(n, arcs, packets)
            if indices is None:
                return None  # only an inconclusive small scale
            result = _complete(n, lifted, [row[pos][0] for row, pos in zip(groups, indices)])
            if result is None:
                raise AssertionError("selected zero paths did not relink")
            return result, set(), ()
    return None, blocked, tuple(sorted(sample))


def screen(n, edges, target):
    """Return Screen('yes' | 'no' | 'hit', ...). See the module docstring.

    For 'hit', generators is an additive superset within the horizon after
    pinning every edge in hit. The witness procedure is polynomial in the horizon.
    This routine does not branch further on the hitting set.
    """
    if not isinstance(n, int) or n < 0 or not isinstance(target, int):
        raise ValueError("Expected a nonnegative part size and integer target.")
    edges = [tuple(e) for e in edges]
    for i, j, z in edges:
        if not all(isinstance(x, int) for x in (i, j, z)) or not (0 <= i < n and 0 <= j < n):
            raise ValueError("Invalid bipartite edge.")
    data = _reference(n, sorted(set(edges)))
    if data is None:
        return Screen("no", None)
    base, lifted = data
    k = target-sum(w for _, _, w in base)
    if k < 0 or k > n*max((z for _, _, z in lifted), default=0):
        return Screen("no", base)
    if k == 0:
        return Screen("yes", base, base)
    limit = 1600*k**7
    scale = 1
    while True:
        trial = _trial(n, lifted, k, scale)
        if trial is not None:
            result, blocked, generators = trial
            if result is not None:
                assert sum(w for _, _, w in result) == target
                return Screen("yes", base, result)
            hit = tuple(base[i] for i in sorted(blocked))
            return Screen("hit" if hit else "no", base, hit=hit, generators=generators)
        if scale == limit:
            raise AssertionError("The theoretical final scale was insufficient.")
        scale = min(limit, 2*scale)
