"""Reference implementation of Section 3 of tu-feasibility.md (Python 3.10+).

This implements the graphic center with nonlinear port tables, not Seymour
decomposition. Group elements are encoded by mixed-radix indices starting at
zero. Blocks map tuples of port values to nonempty sets of permitted labels.
Supply a tuple of demands, indexed by the original nodes. A witness is a tuple
of (port vector, label) pairs, in block order.

No external packages. Run 'python3 graphic_tables.py' for a small example.
"""
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from itertools import combinations, product
from math import prod


class Group:
    def __init__(self, *moduli):
        if any(m < 1 for m in moduli):
            raise ValueError("positive cyclic factors required")
        self.moduli = moduli
        self.order = prod(moduli)
        self.all = frozenset(range(self.order))
        self.tuples = list(product(*(range(m) for m in moduli)))
        self.code = {v: i for i, v in enumerate(self.tuples)}

        def index(a, b, sign):
            return self.code[tuple((x + sign*y) % m
                                   for x, y, m in zip(a, b, moduli))]
        self.plus = [[index(a, b, 1) for b in self.tuples] for a in self.tuples]
        self.minus = [[index(a, b, -1) for b in self.tuples] for a in self.tuples]
        self.scale = [[self.code[tuple(k*x % m for x, m in zip(v, moduli))]
                       for v in self.tuples] for k in range(self.order)]

    def addsets(self, X, Y):
        return {self.plus[x][y] for x in X for y in Y}

    def dot(self, weights, coordinates):
        out = 0
        for a, k in zip(weights, coordinates, strict=True):
            out = self.plus[out][self.scale[k % self.order][a]]
        return out

    def generated(self, values):
        out = {0}
        for a in values:
            if a not in out:
                out = self.addsets(out, [row[a] for row in self.scale])
        return frozenset(out)


@dataclass
class Block:
    nodes: tuple
    table: dict

    def bounds(self):
        return [(min(c), max(c)) for c in zip(*self.table)]

    def fixed(self, t):
        return Block(self.nodes, {t: self.table[t]})

    def check(self, group, labels, n):
        """Check the two table properties before using a supplied block."""
        assert self.table and len(self.nodes) <= 3
        assert all(0 <= v < n for v in self.nodes)
        assert all(len(t) == len(self.nodes) and A and set(A) <= labels
                   for t, A in self.table.items())
        total = sum(next(iter(self.table)))
        intervals = [range(lo, hi+1) for lo, hi in self.bounds()]
        assert set(self.table) == {t for t in product(*intervals) if sum(t) == total}
        for x, X in self.table.items():
            for y, Y in self.table.items():
                sums = group.addsets(X, Y)
                for u, U in self.table.items():
                    if all(min(a, b) <= c <= max(a, b) for a, b, c in zip(x, y, u)):
                        v = tuple(a + b - c for a, b, c in zip(x, y, u))
                        assert sums <= group.addsets(U, self.table[v]), (x, y, u)


def reference(blocks, demands):
    """Integer flow on hubs. Return None iff infeasible."""
    n = len(demands)
    source, sink = n + len(blocks), n + len(blocks) + 1
    adj = [[] for _ in range(sink + 1)]

    def arc(u, v, cap):
        # Mutable residual pair. Keep reverse indices rather than a dense matrix.
        forward = [v, cap, len(adj[v])]
        reverse = [u, 0, len(adj[u])]
        adj[u].append(forward)
        adj[v].append(reverse)
        return reverse

    req = list(demands)
    records = []
    for i, block in enumerate(blocks):
        bounds = block.bounds()
        rem = sum(next(iter(block.table))) - sum(lo for lo, hi in bounds)
        req.append(-rem)
        row = []
        for v, (lo, hi) in zip(block.nodes, bounds):
            req[v] -= lo
            row.append((lo, arc(n+i, v, hi-lo)))
        records.append(row)
    if sum(req):
        return None
    need = 0
    for v, d in enumerate(req):
        if d < 0:
            arc(source, v, -d)
        elif d:
            arc(v, sink, d)
            need += d
    while need:
        seen = {source: None}
        queue = deque([source])
        while queue and sink not in seen:
            u = queue.popleft()
            for edge in adj[u]:
                v, cap, _ = edge
                if cap and v not in seen:
                    seen[v] = (u, edge)
                    queue.append(v)
        if sink not in seen:
            return None
        amount = need
        v = sink
        while v != source:
            v, edge = seen[v]
            amount = min(amount, edge[1])
        v = sink
        while v != source:
            u, edge = seen[v]
            edge[1] -= amount
            adj[v][edge[2]][1] += amount
            v = u
        need -= amount
    answer = [tuple(lo + rev[1] for lo, rev in row) for row in records]
    assert all(t in b.table for t, b in zip(answer, blocks))
    return answer


def components(n, edges):
    """Kosaraju with iterative DFS. SCC numbers increase along the DAG."""
    forward, back = ([[] for _ in range(n)] for _ in range(2))
    for u, v, *_ in edges:
        forward[u].append(v)
        back[v].append(u)
    seen = set()
    post = []
    for start in range(n):
        if start in seen:
            continue
        stack = [start]
        while stack:
            u = stack.pop()
            if u < 0:
                post.append(~u)
            elif u not in seen:
                seen.add(u)
                stack.append(~u)
                stack.extend(forward[u])
    comp = [-1]*n
    parts = []
    for start in reversed(post):
        if comp[start] >= 0:
            continue
        part = []
        stack = [start]
        while stack:
            u = stack.pop()
            if comp[u] < 0:
                comp[u] = len(parts)
                part.append(u)
                stack.extend(back[u])
        parts.append(part)
    assert all(comp[u] <= comp[v] for u, v, *_ in edges)
    return comp, parts


def potentials(g, n, edges, H):
    """Potential lifts and cycle subgroup containing H, using original labels."""
    comp, parts = components(n, edges)
    adj = [[] for _ in range(n)]
    for u, v, a in edges:
        if comp[u] == comp[v]:
            adj[u].append((v, a))
    pi = [None]*n
    gains = set(H)
    for part in parts:
        root = part[0]
        pi[root] = 0
        stack = [root]
        while stack:
            u = stack.pop()
            for v, a in adj[u]:
                z = g.plus[pi[u]][a]
                if pi[v] is None:
                    pi[v] = z
                    stack.append(v)
                gains.add(g.minus[z][pi[v]])
    return pi, g.generated(gains)


def reserve(g, L, blocks, ref, baseline):
    S, marked = {0}, set()
    for i, block in enumerate(blocks):
        offsets = {g.minus[a][baseline[i]] for a in block.table[ref[i]]}
        new = g.addsets(S, offsets)
        if new != S:
            S = new
            marked.add(i)
    # Earlier discarded summands still stabilize S after all additions.
    H = frozenset(h for h in L if g.addsets(S, {h}) == S)
    assert H <= S and len(marked) < len(L)
    return marked, H


def internal_arcs(g, block, t, a):
    for j in range(len(t)):
        for k in range(len(t)):
            if j == k:
                continue
            u = list(t)
            u[j] -= 1
            u[k] += 1
            for b in block.table.get(tuple(u), ()):
                yield j, k, g.minus[b][a]


def find_reduction(g, L, H, blocks, ref, baseline, reserved, budget):
    """Deleting whole blocks is equivalent for the sufficient bound:
    any b deleted port vertices touch at most b blocks."""
    free = [i for i in range(len(blocks)) if i not in reserved]
    origins = []
    edges = []
    ports_at = defaultdict(list)
    for i in free:
        start = len(origins)
        for v in blocks[i].nodes:
            p = len(origins)
            origins.append(i)
            for old in ports_at[v]:
                edges.extend(((p, old, 0), (old, p, 0)))
            ports_at[v].append(p)
        for j, k, a in internal_arcs(g, blocks[i], ref[i], baseline[i]):
            edges.append((start+j, start+k, a))
    for size in range(min(len(free), budget)+1):
        for deleted in combinations(free, size):
            marked = reserved.union(deleted)
            left = [(u, v, a) for u, v, a in edges
                    if origins[u] not in marked and origins[v] not in marked]
            _, K = potentials(g, len(origins), left, H)
            if K < L:
                return marked, K
    return None


def balances(blocks, positions, n):
    out = [0]*n
    for b, t in zip(blocks, positions, strict=True):
        for v, x in zip(b.nodes, t, strict=True):
            out[v] += x
    return tuple(out)


def label_sums(g, blocks, positions):
    totals = {0}
    for b, t in zip(blocks, positions, strict=True):
        totals = g.addsets(totals, b.table[t])
    return totals


def brute(g, blocks, demands):
    """Independent outer enumeration for small instances."""
    out = set()
    for positions in product(*(b.table for b in blocks)):
        if balances(blocks, positions, len(demands)) == tuple(demands):
            out.update(label_sums(g, blocks, positions))
    return out


def bounded_vectors(keys, widths, remaining):
    """Enumerate positive supports directly. Avoid a product over zero ports."""
    for k in range(min(remaining, len(keys))+1):
        for chosen in combinations(keys, k):
            for vals in product(*(range(1, min(remaining, widths[e])+1) for e in chosen)):
                if sum(vals) == remaining:
                    yield dict(zip(chosen, vals))


class Solver:
    """All attainable labels with checked witnesses, using a trial budget."""
    def __init__(self, group, audit=False):
        self.g = group
        self.audit = audit
        self.stats = Counter()

    def upper(self, blocks, demands, budget, L=None, depth=0):
        g = self.g
        L = g.all if L is None else L
        self.stats["calls"] += 1
        self.stats["depth"] = max(self.stats["depth"], depth)
        if self.audit:
            for block in blocks:
                block.check(g, L, len(demands))
        ref = reference(blocks, demands)
        if ref is None:
            return set()
        if len(L) == 1:
            return {0}
        if all(len(b.table) == 1 for b in blocks):
            return label_sums(g, blocks, ref)
        baseline = [min(block.table[t]) for block, t in zip(blocks, ref)]
        marked, H = reserve(g, L, blocks, ref, baseline)
        if H == L:
            self.stats["saturated"] += 1
            return set(L)
        if len(H) > 1:
            self.stats["proper_reserve"] += 1
        reduction = find_reduction(g, L, H, blocks, ref, baseline, marked, budget)
        if reduction is None:
            self.stats["upper_fallback"] += 1
            return set(L)
        marked, K = reduction
        self.stats["proper_recursions"] += 1
        if len(K) > 1:
            self.stats["nontrivial_K"] += 1
        return self.reopen(blocks, ref, baseline, sorted(marked), K,
                           len(demands), budget, depth)

    def reopen(self, blocks, ref, baseline, marked, K, n, budget, depth):
        g = self.g
        frozen = set(marked)
        live = [i for i in range(len(blocks)) if i not in frozen]
        hubs = {i: n+a for a, i in enumerate(live)}
        arcs, direct = [], []
        for i in live:
            block = blocks[i]
            for j, (v, (lo, hi)) in enumerate(zip(block.nodes, block.bounds())):
                t = ref[i][j]
                if lo < t:
                    arcs.append((v, hubs[i], (i, j), -1, t-lo))
                if t < hi:
                    arcs.append((hubs[i], v, (i, j), 1, hi-t))
            for j, k, a in internal_arcs(g, block, ref[i], baseline[i]):
                direct.append((block.nodes[j], block.nodes[k], a))
        pi, test = potentials(g, n, direct, K)
        assert test == K
        comp, parts = components(n+len(live), arcs)
        # Signed deviations on intercomponent ports and their endpoint SCCs.
        cross = {}
        for u, v, key, sign, width in arcs:
            if comp[u] != comp[v]:
                assert key not in cross
                cross[key] = (comp[u], comp[v], sign, width)
        widths = {key: data[3] for key, data in cross.items()}
        self.stats["cross_ports"] += len(cross)
        out = set()
        for pins in product(*(blocks[i].table for i in marked)):
            need = [0]*n
            sums = {0}
            for i, t in zip(marked, pins):
                sums = g.addsets(sums, blocks[i].table[t])
                for v, a, b in zip(blocks[i].nodes, ref[i], t):
                    need[v] += a-b
            states = {(): sums}
            prefix_out = 0
            for c, part in enumerate(parts):
                nodes = [v for v in part if v < n]
                local = [i for i in live if comp[hubs[i]] == c]
                outgoing = [e for e, data in cross.items() if data[0] == c]
                prefix_out -= sum(need[v] for v in nodes)
                new = defaultdict(set)
                for state, values in states.items():
                    previous = dict(state)
                    passing = {e: x for e, x in previous.items() if cross[e][1] > c}
                    remaining = prefix_out - sum(passing.values())
                    if remaining < 0:
                        continue
                    for leaving in bounded_vectors(outgoing, widths, remaining):
                        all_values = previous | leaving
                        fixed = {e: x*cross[e][2] for e, x in all_values.items()}
                        next_state = tuple(sorted((passing | leaving).items()))
                        gains = self.local_values(blocks, ref, baseline, K, need, nodes,
                                                  local, pi, cross, fixed, budget, depth)
                        if gains:
                            new[next_state].update(g.addsets(values, gains))
                states = new
                if not states:
                    break
            out.update(states.get((), ()))
        return out

    def local_values(self, blocks, ref, baseline, K, need, nodes,
                     local, pi, cross, fixed, budget, depth):
        g = self.g
        self.stats["component_transitions"] += 1
        index = {v: j for j, v in enumerate(nodes)}
        target = [need[v] for v in nodes]
        for (i, j), value in fixed.items():
            v = blocks[i].nodes[j]
            if v in index:
                target[index[v]] -= value
        small = []
        offset = 0
        hot = []
        for i in local:
            b = blocks[i]
            # Fixed coordinates may join distinct SCCs without a residual arc.
            outer = [j for j, v in enumerate(b.nodes) if v not in index]
            inner = [j for j, v in enumerate(b.nodes) if v in index]
            inner_nodes = tuple(index[b.nodes[j]] for j in inner)
            active = any((i, j) in fixed for j in outer)
            choices = {}
            for t, labels in b.table.items():
                if any(t[j]-ref[i][j] != fixed.get((i, j), 0) for j in outer):
                    continue
                point = tuple(t[j]-ref[i][j] for j in inner)
                if active:
                    choices[point] = labels
                else:
                    weight = g.dot([pi[b.nodes[j]] for j in inner], point)
                    shift = g.plus[baseline[i]][weight]
                    transformed = {g.minus[a][shift] for a in labels}
                    assert transformed <= K
                    choices[point] = transformed
            if not choices:
                return set()
            reduced = Block(inner_nodes, choices)
            if active:
                self.stats["boundary_hubs"] += 1
                hot.append(reduced)
            else:
                offset = g.plus[offset][baseline[i]]
                small.append(reduced)
        out = set()
        for assignment in product(*(b.table for b in hot)):
            supplied = balances(hot, assignment, len(nodes))
            residual = [x-y for x, y in zip(target, supplied)]
            add = g.plus[offset][g.dot([pi[v] for v in nodes], residual)]
            hot_values = label_sums(g, hot, assignment)
            if small:
                inner_values = self.upper(small, residual, budget, K, depth+1)
            else:
                inner_values = set() if any(residual) else {0}
            out.update(g.plus[add][v] for v in g.addsets(hot_values, inner_values))
        return out

    def solve(self, blocks, demands):
        g = self.g
        unknown = set(g.all)
        found = {}
        for budget in range(len(blocks)+1):
            self.stats["budget"] = max(self.stats["budget"], budget)
            unknown.intersection_update(self.upper(blocks, demands, budget))
            for goal in sorted(unknown):
                current = list(blocks)
                for i, block in enumerate(blocks):
                    for t in sorted(block.table):
                        current[i] = block.fixed(t)
                        if goal in self.upper(current, demands, budget):
                            break
                    else:
                        self.stats["greedy_miss"] += 1
                        break
                else:
                    choices = {0: ()}
                    for block in current:
                        t = next(iter(block.table))
                        choices = {g.plus[a][b]: w+((t, b),)
                                   for a, w in choices.items() for b in block.table[t]}
                    if goal in choices and balances(current, [p for p, _ in choices[goal]],
                                                   len(demands)) == tuple(demands):
                        found[goal] = choices[goal]
            unknown.difference_update(found)
            if not unknown:
                return found
        raise AssertionError("Deletion of all blocks should have been available")


if __name__ == "__main__":
    group = Group(5)
    example = [
        Block((0, 1, 2), {(0, 0, 0): {0}, (-1, 1, 0): {1},
                          (0, -1, 1): {2}, (-1, 0, 1): {3, 4}}),
        Block((2, 0), {(0, 0): {0}, (-1, 1): {0}}),
    ]
    solver = Solver(group, audit=True)
    result = solver.solve(example, (0, 0, 0))
    assert set(result) == brute(group, example, (0, 0, 0)) == {0, 3, 4}
    print("attainable", sorted(result))
    for a in sorted(result):
        print(a, result[a])
    print(dict(solver.stats))
