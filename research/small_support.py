"""Search outside a fixed number of forbidden sums on bipartite matchings.

Orders can be zero for Z. No enumeration of the input group. The finite
model search is intended for small forbidden sets. See small-support.md.
Research draft awaiting independent review. Standard library only.
"""

from functools import lru_cache
from itertools import combinations_with_replacement, count

from fixed_group import Group
from mod3 import _components, _directed, _matching


def _orders(size, divisor=1):
    """Invariant-factor forms, starting with the cyclic one."""
    if size == 1:
        yield ()
        return
    if size % divisor == 0:
        yield (size,)
    i = max(2, divisor)
    while i*i <= size:
        if size % (i*i) == 0:
            for rest in _orders(size//i, i):
                yield (i,)+rest
        i += divisor


@lru_cache(maxsize=64)
def _model(types):
    """Realize an equality pattern of triples, preserving inequalities too."""
    if not types:
        return (), ()
    for size in count(max(rel for row in types for _, _, rel in row)+1):
        for orders in _orders(size):
            group = Group(orders)
            values = sorted(group.full)
            index = {v: k for k, v in enumerate(values)}
            add = [[index[group.add(u, v)] for v in values] for u in values]
            assigned = []
            to_value, to_kind = {}, {}

            def search():
                k = len(assigned)
                if k == len(types):
                    return tuple(values[j] for j in assigned)
                for c in range(size if k else 1):
                    if c in assigned:
                        continue
                    assigned.append(c)
                    inserted = []
                    for i, j, kind in types[k]:
                        v = add[add[assigned[i]][assigned[j]]][c]
                        if to_value.get(kind, v) != v or to_kind.get(v, kind) != kind:
                            break
                        if kind not in to_value:
                            to_value[kind] = v
                            to_kind[v] = kind
                            inserted.append(kind)
                    else:
                        result = search()
                        if result is not None:
                            return result
                    for kind in inserted:
                        del to_kind[to_value.pop(kind)]
                    assigned.pop()
                return None

            image = search()
            if image is not None:
                return orders, image


class Sums:
    """A product of copies of Z (order 0) and finite cyclic groups."""

    def __init__(self, orders):
        self.orders = tuple(orders)
        if any(not isinstance(x, int) or x < 0 for x in self.orders):
            raise ValueError("Orders must be nonnegative integers.")
        self.zero = (0,)*len(self.orders)

    def norm(self, label):
        label = tuple(label)
        if len(label) != len(self.orders) or not all(isinstance(x, int) for x in label):
            raise ValueError("Expected one integer per coordinate.")
        return tuple(v % m if m else v for v, m in zip(label, self.orders))

    def add(self, u, v):
        return self.norm(a+b for a, b in zip(u, v))

    def sub(self, u, v):
        return self.norm(a-b for a, b in zip(u, v))

    def _total(self, values):
        z = self.zero
        for x in values:
            z = self.add(z, x)
        return z

    def _inputs(self, n, edges):
        if not isinstance(n, int) or n < 0:
            raise ValueError("Part size must be a nonnegative integer.")
        raw = {}
        for i, j, value in edges:
            value = tuple(value)
            if not (isinstance(i, int) and isinstance(j, int) and 0 <= i < n and 0 <= j < n):
                raise ValueError("Invalid endpoint.")
            raw.setdefault((i, j, self.norm(value)), (i, j, value))
        return raw

    def model(self, blocked):
        """Return a finite group and a Freiman 3-isomorphism on the normalized input."""
        b = sorted({self.norm(t) for t in blocked})
        kinds, types = {}, []
        for k, a in enumerate(b):
            row = []
            for i, j in combinations_with_replacement(range(k+1), 2):
                x = self.add(a, self.add(b[i], b[j]))
                row.append((i, j, kinds.setdefault(x, len(kinds))))
            types.append(tuple(row))
        orders, image = _model(tuple(types))
        return Group(orders), dict(zip(b, image))

    def _outside(self, n, edges, g, code):
        """Decide whether a matching has sum outside the domain of code."""
        edge = {(u, v): x for u, v, x in edges}
        ref = _matching(n, edge)
        if ref is None:
            return False
        base = [edge[i, j] for i, j in enumerate(ref)]
        offset = self._total(base)
        if offset not in code:
            return True
        if n == 0:
            return False
        parts = _components(_directed(n, edge, ref))
        part = {v: k for k, block in enumerate(parts) for v in block}
        inv = {v: i for i, v in enumerate(ref)}
        # Every surviving arc is in some assignment. Its index distinguishes
        # parallel copies, including the zero loops of the reference matching.
        arcs, out, back = [], [[] for _ in ref], [[] for _ in ref]
        for i, j, x in edges:
            v = inv[j]
            if part[i] == part[v]:
                out[i].append(len(arcs))
                back[v].append(len(arcs))
                arcs.append((i, v, self.sub(x, base[i])))
        before, after = {}, {}
        for block in parts:
            root = block[0]
            before[root] = after[root] = ()
            queue = [root]
            for u in queue:
                for idx in out[u]:
                    v = arcs[idx][1]
                    if v not in before:
                        before[v] = before[u]+(idx,)
                        queue.append(v)
            queue = [root]
            for v in queue:
                for idx in back[v]:
                    u = arcs[idx][0]
                    if u not in after:
                        after[u] = (idx,)+after[v]
                        queue.append(u)

        samples = {}

        def evaluate(walk):
            """Decompose this closed walk and add the code differences."""
            result = g.zero
            if not walk:
                return result
            path = [arcs[walk[0]][0]]
            pos = {path[0]: 0}
            trace = []
            for idx in walk:
                a, b, _ = arcs[idx]
                assert a == path[-1]
                trace.append(idx)
                if b not in pos:
                    pos[b] = len(path)
                    path.append(b)
                    continue
                start = pos[b]
                cycle = tuple(trace[start:])
                del trace[start:]
                while len(path) > start+1:
                    del pos[path.pop()]
                total = self.add(offset, self._total(arcs[t][2] for t in cycle))
                if total not in code:
                    return None
                samples[cycle] = g.sub(code[total], code[offset])
                result = g.add(result, samples[cycle])
            assert not trace
            return result

        second = [evaluate(before[j]+after[j]) for j in range(n)]
        if None in second:
            return True
        weights = []
        for idx, (u, v, _) in enumerate(arcs):
            first = evaluate(before[u]+(idx,)+after[v])
            if first is None:
                return True
            weights.append(g.sub(first, second[v]))
        # The lift is initially only a candidate. Test every sampled cycle,
        # even the ones which were used to compute its own edge costs.
        for cycle, delta in samples.items():
            if g.total(weights[t] for t in cycle) != delta:
                return True
        used = [(i, v, y) for (i, v, _), y in zip(arcs, weights)]
        allowed = {g.sub(x, code[offset]) for x in code.values()}
        return bool(g.witnesses(n, used).keys() - allowed)

    def outside(self, n, edges, forbidden):
        """An original-edge matching outside the forbidden set, or None."""
        raw = self._inputs(n, edges)
        g, code = self.model(forbidden)
        candidates = sorted(raw)
        if not self._outside(n, candidates, g, code):
            return None
        result, avail = [], list(range(n))
        for i in range(n):
            for u, v, value in candidates:
                if i != u or v not in avail:
                    continue
                cols = {c: k for k, c in enumerate(x for x in avail if x != v)}
                rest = [(a-i-1, cols[b], w) for a, b, w in candidates if a > i and b in cols]
                shifted = {self.sub(k, value): y for k, y in code.items()}
                if self._outside(n-i-1, rest, g, shifted):
                    result.append(raw[i, v, value])
                    avail.remove(v)
                    code = shifted
                    break
            else:
                raise AssertionError("No feasible extension.")
        if self.zero in code:
            raise AssertionError("Returned a forbidden total.")
        return result

    def first(self, n, edges, limit):
        """Return up to limit distinct totals and one witness each.

        If fewer than limit are found, the dictionary is exhaustive.
        """
        if not isinstance(limit, int) or limit < 0:
            raise ValueError("Expected a nonnegative limit.")
        edges = list(self._inputs(n, edges).values())
        answers = {}
        while len(answers) < limit:
            matched = self.outside(n, edges, answers)
            if matched is None:
                break
            value = self._total(x for _, _, x in matched)
            assert value not in answers
            answers[value] = matched
        return answers
