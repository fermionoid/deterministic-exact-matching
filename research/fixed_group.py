"""Bipartite matching over a fixed finite abelian group. Research draft.

A group is specified by positive cyclic orders, e.g. (5,) or (2, 4).
A label is a tuple with one integer per factor. The groups and their elements
are explicitly enumerated. See fixed-group.md for the fixed-group proviso.

No rank evaluations, approximate numerical arithmetic or hidden cutoff.
The search tries successive budgets. A negative answer at any budget is
conclusive. A positive answer requires constructing the claimed matching.
The polynomial bound, conditional on the structural proof, can be enormous.
The answers of this implementation are exact even without that bound.
"""

from itertools import combinations, product

from mod3 import _components, _matching


class Group:
    """A product of cyclic groups. Subgroups share this coordinate system."""

    def __init__(self, orders):
        self.orders = tuple(orders)
        if any(not isinstance(m, int) or m < 1 for m in self.orders):
            raise ValueError("Each cyclic order must be a positive integer.")
        self.zero = (0,)*len(self.orders)
        self.full = frozenset(product(*(range(m) for m in self.orders)))

    def norm(self, v):
        v = tuple(v)
        if len(v) != len(self.orders) or any(not isinstance(x, int) for x in v):
            raise ValueError("Expected one integer per cyclic factor.")
        return tuple(x % m for x, m in zip(v, self.orders))

    def add(self, u, v):
        return tuple((a+b) % m for a, b, m in zip(u, v, self.orders))

    def sub(self, u, v):
        return tuple((a-b) % m for a, b, m in zip(u, v, self.orders))

    def total(self, values):
        s = self.zero
        for v in values:
            s = self.add(s, v)
        return s

    def span(self, values):
        generators = set(values) - {self.zero}
        seen, queue = {self.zero}, [self.zero]
        for x in queue:
            for y in generators:
                z = self.add(x, y)
                if z not in seen:
                    seen.add(z)
                    queue.append(z)
        return frozenset(seen)

    def _decompose(self, adj, removed, group):
        """Topological SCC order, potentials and subgroup of cycle sums."""
        out = [{v for v, _ in row if v not in removed} if i not in removed else set()
               for i, row in enumerate(adj)]
        blocks = [s for s in _components(out) if s[0] not in removed]
        which = {v: i for i, block in enumerate(blocks) for v in block}
        dag = [set() for _ in blocks]
        degrees = [0]*len(blocks)
        pi, defects = {}, set()
        for i, block in enumerate(blocks):
            queue = [block[0]]
            pi[block[0]] = self.zero
            for u in queue:
                for v, label in adj[u]:
                    if v in removed:
                        continue
                    j = which[v]
                    if i != j:
                        if j not in dag[i]:
                            dag[i].add(j)
                            degrees[j] += 1
                    else:
                        proposed = self.add(pi[u], label)
                        if v not in pi:
                            pi[v] = proposed
                            queue.append(v)
                        else:
                            defects.add(self.sub(proposed, pi[v]))
        subgroup = self.span(defects)
        if subgroup == group:
            return None
        assert subgroup < group
        order = [i for i, d in enumerate(degrees) if not d]
        for i in order:
            for j in sorted(dag[i]):
                degrees[j] -= 1
                if not degrees[j]:
                    order.append(j)
        assert len(order) == len(blocks)
        return [blocks[i] for i in order], pi, subgroup

    def _inside(self, adj, block, incoming, leave, pi, subgroup, budget):
        """Return a superset of sums of residual assignments within a block."""
        rows = [u for u in block if u not in leave]
        cols = [v for v in block if v not in incoming]
        index = {v: j for j, v in enumerate(cols)}
        small = [(i, index[v], self.sub(self.add(pi[u], g), pi[v]))
                 for i, u in enumerate(rows) for v, g in adj[u] if v in index]
        shift = self.sub(self.total(pi[v] for v in cols), self.total(pi[u] for u in rows))
        return {self.add(shift, h) for h in self._estimate(len(rows), small, subgroup, budget)}

    def _block_sums(self, adj, removed, blocks, pi, subgroup, budget):
        """A boundary state contains at most |removed| pending column indices."""
        states = {(frozenset(), self.zero)}
        for i in sorted(removed):
            states = {(pending | {v}, self.add(s, g))
                      for pending, s in states for v, g in adj[i] if v not in pending}
        for block in blocks:
            inside = frozenset(block)
            exits = {u: [(v, g) for v, g in adj[u] if v not in inside] for u in block}
            possible = [u for u in block if exits[u]]
            nxt, cache = set(), {}
            for pending, total in states:
                incoming = pending & inside
                elsewhere = pending - incoming
                for leave in combinations(possible, len(incoming)):
                    key = incoming, leave
                    if key not in cache:
                        cache[key] = self._inside(adj, block, incoming, leave, pi, subgroup, budget)
                    vals = cache[key]
                    if not vals:
                        continue
                    for choice in product(*(exits[u] for u in leave)):
                        dest = {v for v, _ in choice}
                        if len(dest) != len(choice) or dest & elsewhere:
                            continue
                        subtotal = self.add(total, self.total(g for _, g in choice))
                        nxt.update((elsewhere | dest, self.add(subtotal, z)) for z in vals)
            states = nxt
        return {z for pending, z in states if pending == removed}

    def _estimate(self, n, edges, group, budget):
        """Always a superset. An exhausted budget deliberately returns the whole group."""
        if not n:
            return {self.zero}
        lookup = {(i, j): g for i, j, g in edges}
        ref = _matching(n, lookup)
        if ref is None:
            return set()
        if len(group) == 1:
            return {self.zero}
        inverse = {j: i for i, j in enumerate(ref)}
        weights = [lookup[i, j] for i, j in enumerate(ref)]
        base = self.total(weights)
        adj = [[] for _ in range(n)]
        for i, j, g in edges:
            adj[i].append((inverse[j], self.sub(g, weights[i])))
        for size in range(min(n, budget)+1):
            for selected in combinations(range(n), size):
                removed = frozenset(selected)
                data = self._decompose(adj, removed, group)
                if data is not None:
                    sums = self._block_sums(adj, removed, *data, budget)
                    return {self.add(base, value) for value in sums}
        return set(group)

    def _prepare(self, n, edges):
        if not isinstance(n, int) or n < 0:
            raise ValueError("Invalid size of a part.")
        original = {}
        for u, v, label in edges:
            if not (isinstance(u, int) and isinstance(v, int) and 0 <= u < n and 0 <= v < n):
                raise ValueError("Invalid endpoint.")
            raw = tuple(label)
            original.setdefault((u, v, self.norm(raw)), (u, v, raw))
        return original

    def _extend(self, n, edges, value, budget):
        """Try one greedy self-reduction using a fixed upper-estimate budget."""
        answer = []
        available = list(range(n))
        for i in range(n):
            for u, v, label in edges:
                if u != i or v not in available:
                    continue
                cols = {j: t for t, j in enumerate(z for z in available if z != v)}
                remaining = [(x-i-1, cols[y], g) for x, y, g in edges if x > i and y in cols]
                need = self.sub(value, label)
                if need in self._estimate(n-i-1, remaining, self.full, budget):
                    answer.append((u, v, label))
                    available.remove(v)
                    value = need
                    break
            else:
                return None
        return answer if value == self.zero else None

    def _certify(self, n, edges, requested):
        original = self._prepare(n, edges)
        edges = sorted(original)
        proved = {}
        possible = set(requested)
        for budget in range(n+1):
            possible.intersection_update(self._estimate(n, edges, self.full, budget))
            assert proved.keys() <= possible
            for value in sorted(possible - proved.keys()):
                witness = self._extend(n, edges, value, budget)
                if witness is not None:
                    result = [original[e] for e in witness]
                    if (len(result) != n or {i for i, _, _ in result} != set(range(n))
                            or {j for _, j, _ in result} != set(range(n))
                            or self.total(g for _, _, g in result) != value):
                        raise AssertionError("Invalid witness.")
                    proved[value] = result
            if possible == proved.keys():
                return proved
        raise AssertionError("Exhaustive budget should settle every target.")

    def witnesses(self, n, edges):
        """Map every attainable label tuple to one list of original edge triples."""
        return self._certify(n, edges, self.full)

    def find_matching(self, n, edges, target):
        """Return original edge triples for the normalized target, or None."""
        label = self.norm(target)
        return self._certify(n, edges, {label}).get(label)
