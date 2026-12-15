"""Exact Matching with bounded distance in units of the double cover's first gap.

Public first_gap(n, edges, target) returns (a, gap, count, witness). The count
is of different selections outside the optimum support, with parallel edge IDs.
a and gap are for the bipartite double cover. None denotes a missing minimum,
second distinct value or witness. Vertices are numbered 0,...,n-1.
"""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations, product
from math import factorial, prod
from operator import index

import networkx as nx

if __package__:
    from .unweighted import maximum
else:
    from unweighted import maximum


def hungarian(a):
    """Primal and integral dual for a complete integer cost grid."""
    a = [tuple(map(index, costs)) for costs in a]
    n = len(a)
    if any(len(costs) != n for costs in a):
        raise ValueError("expected a square grid")
    u, v, row, parent = ([0]*(n+1) for _ in range(4))
    for i in range(1, n+1):
        row[0] = i
        j = 0
        dist = [None]*(n+1)
        seen = [False]*(n+1)
        while row[j]:
            seen[j] = True
            z = row[j]
            for h in range(1, n+1):
                if not seen[h]:
                    d = a[z-1][h-1] - u[z] - v[h]
                    if dist[h] is None or d < dist[h]:
                        dist[h], parent[h] = d, j
            step, q = min((dist[h], h) for h in range(1, n+1) if not seen[h])
            for h in range(n+1):
                if seen[h]:
                    u[row[h]] += step
                    v[h] -= step
                else:
                    dist[h] -= step
            j = q
        while j:
            row[j] = row[parent[j]]
            j = parent[j]
    return -v[0], [i-1 for i in row[1:]], u[1:], v[1:]


def cover(n, E, allowed=None):
    """Return optimum, first gap, doubled edge slack, support, signed states."""
    if n > 2*len(E) or len({v for e in E for v in e[:2]}) < n:
        return None
    M = [[n+1]*n for _ in range(n)]
    for i, j, w in E:
        M[i][j] = M[j][i] = min(M[i][j], w)
    a, row, left, right = hungarian(M)
    if a > n:
        return None
    h = [u+v for u, v in zip(left, right)]
    w2 = [2*c-h[i]-h[j] for i, j, c in E]
    assert min(w2, default=0) >= 0
    # Contract any one optimal permutation. A position is in the support
    # iff it is on a zero-slack directed cycle. Shortest positive cycle
    # length equals twice the first gap.
    D = nx.DiGraph()
    D.add_nodes_from(range(n))
    for e, (i, j, _) in enumerate(E):
        for x, y in [(i, row[j]), (j, row[i])]:
            if not D.has_edge(x, y) or D[x][y]['weight'] > w2[e]:
                D.add_edge(x, y, weight=w2[e])
    d = dict(nx.all_pairs_dijkstra_path_length(D))
    base, positive = set(), []
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for e, (i, j, _) in enumerate(E):
        for x, y in [(i, row[j]), (j, row[i])]:
            if x in d[y]:
                if allowed is not None:
                    allowed.add(e)  # Used by some assignment, regardless of cost.
                val = w2[e]+d[y][x]
                if val == 0:
                    base.add(e)
                    G.add_edge(i, j)
                elif w2[e] > 0:
                    positive.append(val)
    gap = min(positive, default=None)
    if gap is not None:
        assert gap % 2 == 0
        gap //= 2
    # State 2b and 2b+1 form a conjugate pair; -1 marks fixed blocks.
    states = [-1]*n
    parts = []
    for S in nx.connected_components(G):
        H = G.subgraph(S)
        if nx.is_bipartite(H):
            for v, c in nx.bipartite.color(H).items():
                states[v] = 2*len(parts)+c
            parts.append(frozenset(S))
    return a, gap, w2, base, states, parts


def decompose_lengths(m, available, q):
    """Sorted template lists; the denominator accounts for repeated sizes."""
    stack = [(0, m, q)]
    word = []
    while stack:
        i, rest, budget = stack.pop()
        del word[len(stack):]
        if budget <= 0 or i == len(available) or available[i] > rest:
            continue
        h = available[i]
        word.append(h)
        yield tuple(word)
        stack.append((i+1, rest, budget))
        stack.append((i, rest-h, budget-1))


def cuts(n, bound):
    if n <= bound:
        # Lexicographically largest bit string: cut every arc.
        yield frozenset(range(n))
    else:
        # Cutting additional arcs cannot create a cycle.
        for c in combinations(range(n), bound):
            yield frozenset(c)


def closure(rel):
    pairs = set(rel)
    for z in {x for e in rel for x in e}:
        pre = [u for u, v in pairs if v == z]
        post = [v for u, v in pairs if u == z]
        pairs.update(product(pre, post))
    if any(u == v for u, v in pairs):
        return None
    return frozenset(pairs)


def next_cuts(alts, closed, labels, nxt, cut, bins, retained, bound):
    """All candidate cuts, determinized. Even differing bins favor a rival."""
    if bound >= len(nxt):
        return alts
    for i in sorted(closed):
        u, v = labels[i], labels[nxt[i]]
        new = set()
        for size, delta, rel in alts:
            for delete in (False, True):
                if size+delete > bound:
                    continue
                ext = rel if delete else closure(rel | {(u, v), (v ^ 1, u ^ 1)})
                if ext is None:
                    continue
                first = delta if delete == (i in cut) else min(delta, bins[i])
                new.add((size+delete, first, ext))
        alts = new
    return frozenset((s, a, frozenset((i, j) for i, j in R
                                     if i in retained and j in retained))
                     for s, a, R in alts)


def block_shapes(ends, prev, nxt, cut, done, last, max_block):
    """Choose source/sink blocks. Each block is named by its smallest position."""
    def extensions(candidates):
        i, *tail = candidates
        if not all_isolated:
            yield (), tail
        for cnt in range(min(max_block-1, len(tail))+1):
            for T in combinations(tail, cnt):
                B = (i,) + T
                rest = [p for p in tail if p not in T]
                for word in product((0, 1), repeat=cnt):
                    signs = (0,) + word
                    sources = []
                    for orientation in (0, 1):
                        inc = [prev[p] if bit == orientation else p
                               for p, bit in zip(B, signs)]
                        neighbors = [prev[p] if bit == orientation else nxt[p]
                                     for p, bit in zip(B, signs)]
                        incoming = [j for e, j in zip(inc, neighbors) if e not in cut]
                        if all(j in done for j in incoming):
                            sources.append(incoming)
                    if not sources or (done and any(last.isdisjoint(I) for I in sources)):
                        continue
                    yield (tuple(zip(B, signs)),), rest

    # If every remaining position is isolated they all have to be consumed now.
    all_isolated = len(ends) + len(done) == len(nxt) and all(
        (prev[i] in cut or prev[i] in done) and
        (i in cut or nxt[i] in done) for i in ends)
    if not ends:
        return
    stack = [((), extensions(sorted(ends)))]
    while stack:
        prefix, it = stack[-1]
        step = next(it, None)
        if step is None:
            stack.pop()
            continue
        block, rest = step
        shape = prefix + block
        if rest:
            stack.append((shape, extensions(rest)))
        elif shape:
            yield shape


class Router:
    """Directed step number 2e or 2e+1 specifies an edge and its first port."""
    def __init__(self, pairs, states, ordinary, inside_ok, budget, gap):
        self.u = [u for x, y, _ in pairs for u in (x, y)]
        self.cost = [c for x, y, c in pairs]
        self.start = [states[x] for x in self.u]
        self.stop = [self.start[i ^ 1] ^ 1 for i in range(len(self.u))]
        self.ordinary = ordinary
        self.inside_ok = inside_ok
        self.budget, self.gap = budget, gap
        self.needed = (1 << (len(pairs)-ordinary))-1
        self.steps = [[] for _ in range(max(states, default=-1)+2)]
        for e, s in enumerate(self.start):
            self.steps[s].append(e)
        self.open_states = [s for s, L in enumerate(self.steps) if L]

    def table(self, bound=None):
        m = len(self.cost)
        needed = m-self.ordinary
        b = (self.budget+needed*self.gap)//self.gap
        ans = int(self.budget == 0 and not needed)
        if b == 0:
            return ans
        K = 2*b
        H = 64*(2*K+1).bit_length()
        required = min(m, 2*H*K*(1+(8*K-1).bit_length()))
        if bound is None:
            bound = required
        elif bound < required:
            raise AssertionError("truncated sums need one_template(), not table()")
        # Exclude lengths with no single walk in the directed state graph.
        possible = set()
        for s in self.open_states:
            level = {s: 0}
            for d in range(1, m+1):
                after = {}
                for u, price in level.items():
                    for e in self.steps[u]:
                        val = price+self.cost[e//2]
                        v = self.stop[e]
                        if val <= self.budget+needed*self.gap and (
                                v not in after or val < after[v]):
                            after[v] = val
                if s in after:
                    possible.add(d)
                level = after
                if not level:
                    break
        for lengths in decompose_lengths(m, sorted(possible), b):
            value = self.one_template(lengths, bound, 2*b)
            denom = prod(2*d for d in lengths)*prod(factorial(k) for k in Counter(lengths).values())
            assert value % denom == 0
            ans += value//denom
        return ans

    def block_ok(self, visits):
        A, B = [], []
        S = set()
        tag = None
        for arriving, leaving in visits:
            if self.start[arriving] != (self.start[leaving] ^ 1):
                return False
            tag = self.start[leaving]//2
            if self.start[arriving] & 1:
                arriving, leaving = leaving, arriving
            A.append(arriving)
            B.append(leaving)
            S.update((self.u[arriving], self.u[leaving]))
        ordered = [b for a, b in sorted(zip(A, B))]
        return (len(S) == 2*len(visits) and ordered == sorted(B)
                and self.inside_ok(tag, frozenset(S)))

    def cumulant(self, visits):
        n = len(visits)
        if not n:
            raise ValueError("empty block")
        if len(set(visits)) == 1:
            # One repeated port cannot occur twice in a feasible subblock.
            return (-1)**(n-1)*factorial(n-1) if self.block_ok(visits[:1]) else 0
        # f[mask,k] counts partitions of mask into k locally valid blocks.
        # Each step takes the block containing the least remaining element.
        levels = [defaultdict(int) for _ in range(n+1)]
        levels[n][(1 << n)-1, 0] = 1
        for size in range(n, 0, -1):
            for (mask, k), ways in levels[size].items():
                V = [i for i in range(n) if mask >> i & 1]
                for length in range(size):
                    for T in combinations(V[1:], length):
                        block = (V[0],) + T
                        if self.block_ok([visits[i] for i in block]):
                            rest = mask ^ sum(1 << i for i in block)
                            levels[size-length-1][rest, k+1] += ways
        return sum((-1)**(k-1)*factorial(k-1)*ways
                   for (_, k), ways in levels[0].items())

    def one_template(self, lengths, bound, max_block):
        nxt = []
        ranges = []
        for h in lengths:
            s = len(nxt)
            ranges.append(frozenset(range(s, s+h)))
            nxt.extend(range(s+1, s+h))
            nxt.append(s)
        n = len(nxt)
        prev = [0]*n
        for i, j in enumerate(nxt):
            prev[j] = i
        total = 0
        positions = frozenset(range(n))
        if n <= bound:
            # All positions fit in the parameter-sized boundary. Equivalently
            # sum the partition inversion symbolically after fixing the image.
            return self.small_template(nxt)
        equal = 2*n+3
        for cut in cuts(n, bound):
            if any(cut.isdisjoint(r) for r in ranges):
                continue
            bins = [2*sum(j < i for j in cut) + int(i in cut) for i in range(n)]
            dp = [defaultdict(int) for _ in range(n+1)]
            empty = frozenset()
            dp[0][(empty, empty, (), frozenset({(0, equal, empty)}), 0, 0)] = 1
            for layer in range(n):
                for (done, last, frontier, alts, used, mask), val in dp[layer].items():
                    if not val:
                        continue
                    ends = {i for i in positions-done if
                            i in cut or prev[i] in cut or nxt[i] in done or prev[i] in done}
                    for blocks in block_shapes(ends, prev, nxt, cut, done, last, max_block):
                        labels = {p: 2*block[0][0]+bit for block in blocks for p, bit in block}
                        batch = frozenset(labels)
                        now = done | batch
                        active = {e: a for e, a, form in frontier}
                        for e, a, form in frontier:
                            labels[e if e in done else nxt[e]] = form
                        fresh = sorted((batch | {prev[i] for i in batch})-active.keys())
                        exposed = set(active) | set(fresh)
                        closed = {e for e in exposed if e in now and nxt[e] in now}
                        keep = tuple(sorted(exposed-closed))
                        forms = [labels[e if e in now else nxt[e]] for e in keep]
                        retained = set(forms) | {s ^ 1 for s in forms}
                        rivals = next_cuts(alts, closed, labels, nxt, cut, bins, retained, bound)
                        if not rivals or (layer+len(batch) == n and any(
                                delta % 2 == 0 for _, delta, _ in rivals)):
                            continue
                        # State of all positions in each new block, then steps.
                        choices = []
                        for block in blocks:
                            forced = set()
                            for p, bit in block:
                                if prev[p] in active:
                                    forced.add(self.stop[active[prev[p]]] ^ bit)
                                if p in active:
                                    forced.add(self.start[active[p]] ^ bit)
                            if len(forced) > 1:
                                break
                            opts = forced or range(len(self.steps))
                            choices.append([s for s in opts if all(
                                self.steps[s ^ bit] for p, bit in block)])
                        if len(choices) < len(blocks):
                            continue
                        for tags in product(*choices):
                            at = {p: s ^ bit for block, s in zip(blocks, tags) for p, bit in block}
                            possible = []
                            for e in fresh:
                                if e in at:
                                    arcs = self.steps[at[e]]
                                    if nxt[e] in at:
                                        arcs = [a for a in arcs if self.stop[a] == at[nxt[e]]]
                                else:
                                    arcs = [a ^ 1 for a in self.steps[at[nxt[e]] ^ 1]]
                                possible.append(arcs)
                            for selected in product(*possible):
                                price, seen = used, mask
                                for a in selected:
                                    edge = a // 2
                                    if edge < self.ordinary:
                                        price += self.cost[edge]
                                        if price > self.budget:
                                            break
                                    else:
                                        bit = 1 << (edge-self.ordinary)
                                        if seen & bit:
                                            break
                                        seen |= bit
                                else:
                                    arcs = dict(active)
                                    arcs.update(zip(fresh, selected))
                                    v = val
                                    for block in blocks:
                                        v *= self.cumulant(tuple(
                                            (arcs[prev[i]] ^ 1, arcs[i]) for i, _ in block))
                                        if not v:
                                            break
                                    if v:
                                        front = tuple((i, arcs[i], f) for i, f in zip(keep, forms))
                                        dp[len(now)][now, batch, front, rivals, price, seen] += v
            for key, v in dp[n].items():
                if key[-2:] == (self.budget, self.needed):
                    total += v
        return total

    def small_template(self, nxt):
        # This case is entered only for n <= B(K). Enumerate the oriented
        # walk images directly and reject repeats or failed final pairings.
        n = len(nxt)
        opts = [((), frozenset(), 0)]
        for i in range(n):
            new = []
            for walk, used, w in opts:
                candidates = (self.steps[self.stop[walk[-1]]] if i and nxt[i-1] == i
                              else range(len(self.u)))
                for a in candidates:
                    e = a//2
                    if e in used:
                        continue
                    cost = w+(self.cost[e] if e < self.ordinary else 0)
                    if cost > self.budget:
                        continue
                    if nxt[i] <= i and self.stop[a] != self.start[(walk+(a,))[nxt[i]]]:
                        continue
                    new.append((walk+(a,), used | {e}, cost))
            opts = new
        total = 0
        for walk, used, w in opts:
            if w != self.budget or any(i not in used for i in range(self.ordinary, len(self.cost))):
                continue
            visits = defaultdict(list)
            for i, a in enumerate(walk):
                visits[self.stop[a]//2].append((a ^ 1, walk[nxt[i]]))
            total += all(self.block_ok(L) for L in visits.values())
        return total


def first_gap(n, edges, target):
    """See module docstring. Edge triples are (u,v,red_bit); loops not accepted."""
    n, target = index(n), index(target)
    E = [tuple(map(index, e)) for e in edges]
    if n < 0 or any(not (0 <= u < n and 0 <= v < n and u != v and c in (0,1))
                    for u, v, c in E):
        raise ValueError('invalid graph')
    allowed = set()
    info = cover(n, E, allowed)
    if info is None:
        return None, None, 0, None
    a, gap = info[:2]
    rem = 2*target-a
    if n % 2 or rem < 0 or target > n//2:
        return a, gap, 0, None
    # The positions that occur in any assignment split into independent
    # components. A perfect matching uses only these edges. The optimum
    # support is the union of local supports, so projected counts multiply.
    graph = nx.Graph()
    graph.add_edges_from(E[i][:2] for i in sorted(allowed))
    components = list(nx.connected_components(graph))
    if len(components) < 2:
        return _connected(n, E, target, info)
    rows = {0: (1, ())}
    for C in components:
        if len(C) % 2:
            return a, gap, 0, None
        ids = [i for i in sorted(allowed) if E[i][0] in C]
        names = {v: i for i, v in enumerate(sorted(C))}
        local = [(names[E[i][0]], names[E[i][1]], E[i][2]) for i in ids]
        data = cover(len(C), local)
        low = data[0]
        nxt = {}
        for r in range((low+1)//2, min(len(C), low+rem)//2+1):
            _, _, count, sample = _connected(len(C), local, r, data)
            if not count:
                continue
            delta = 2*r-low
            witness = tuple(ids[i] for i in sample)
            for w, (ways, M) in rows.items():
                if w+delta <= rem:
                    old, first = nxt.get(w+delta, (0, None))
                    nxt[w+delta] = (old+ways*count, first if old else M+witness)
        if not nxt:
            return a, gap, 0, None
        rows = nxt
    count, witness = rows.get(rem, (0, None))
    return a, gap, count, witness


def _connected(n, E, target, info):
    a, gap, w2, base, states, parts = info
    bad = a, gap, 0, None
    rem = 2*target-a
    if n % 2 or rem < 0 or target > n//2:
        return bad
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for i in sorted(base):
        u, v, _ = E[i]
        G.add_edge(u, v, tag=i)

    def complete(V):
        if len(V) % 2:
            return None
        ids = {v: i for i, v in enumerate(sorted(V))}
        pairs = list(G.subgraph(V).edges())
        M = maximum(len(V), [(ids[u], ids[v]) for u, v in pairs])
        if len(M)*2 != len(V):
            return None
        return tuple(G.edges[pairs[j]]['tag'] for j in M)

    if rem == 0:
        witness = complete(set(range(n)))
        return a, gap, int(witness is not None), witness
    if gap is None or rem < gap:
        return bad
    k = rem//gap
    fixed = {i for i, s in enumerate(states) if s < 0}
    touch, free = [], []
    for i, (u, v, c) in enumerate(E):
        if i not in base and w2[i] <= rem:
            (touch if u in fixed or v in fixed else free).append(i)

    @lru_cache(None)
    def feasible(block, deleted):
        return complete(parts[block]-deleted) is not None

    total, witness = 0, None
    for h in range(min(len(touch), 2*k)+1):
        for Z in combinations(touch, h):
            occupied = {v for i in Z for v in E[i][:2]}
            terminal = sorted(occupied-fixed)
            if len(occupied) != 2*h or len(terminal)%2 or complete(fixed-occupied) is None:
                continue
            budget = rem-sum(w2[i] for i in Z)
            if budget < 0:
                continue
            aux = [(u,v,2*gap) for u,v in zip(terminal[::2], terminal[1::2])]
            def solve(ids):
                pairs = [(E[i][0],E[i][1],w2[i]) for i in ids]+aux
                return Router(pairs, states, len(ids), feasible, budget, 2*gap).table()
            ids = [i for i in free if w2[i] <= budget and occupied.isdisjoint(E[i][:2])]
            count = solve(ids)
            total += count
            if witness is not None or not count:
                continue
            for i in tuple(ids):
                other = [j for j in ids if j != i]
                if solve(other):
                    ids = other
            selected = tuple(ids)+Z
            occupied = {v for i in selected for v in E[i][:2]}
            rest = complete(set(range(n))-occupied)
            assert rest is not None and len(occupied) == 2*len(selected)
            witness = selected+rest
            assert sum(E[i][2] for i in witness) == target
    return a, gap, total, witness

