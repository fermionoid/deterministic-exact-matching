"""Two-ring NO instances. Standard library only. See stress.md."""

import argparse
import json
from collections import defaultdict
from random import Random


class Rings:
    def __init__(self, s):
        if type(s) is not int or s < 2:
            raise ValueError("s must be an integer >= 2")
        self.s = s
        self.a = a = 4 * s + 4
        self.k = a * a - a - 1
        self.m = m = a * (2 * a + 1)
        self.rings = [[0, *range(1, a), 0], [0, *range(a, 2 * a), 0]]
        self.layers = [range(2 * a)]
        self.layers.extend(range(a * (h + 1), a * (h + 2)) for h in range(1, 2 * a))
        self.layer = {v: h for h, ids in enumerate(self.layers) for v in ids}
        step = {0: 0}
        self.red = set()
        for ring in self.rings:
            self.red.update(zip(ring, ring[1:]))
            step.update((h, d) for d, h in enumerate(ring[1:-1], start=1))
        self.price = [-step[self.layer[v]] for v in range(m)]
        self.price += [-z for z in self.price]
        self.edge = {}
        for h, j in sorted(self.red | {(u, u) for u in range(2 * a)}):
            for v in self.layers[h]:
                for w in self.layers[j]:
                    if v != w:
                        self.edge[v, m + w] = int(h != j)

    def instance(self):
        return {
            "n": 2 * self.m,
            "r": self.k,
            "edges": [[v, w, c] for (v, w), c in self.edge.items()],
        }

    def unconstrained(self, i, j):
        """With no pins, choose blue edges first, then fill transfers."""
        counts = [i + j] + [i] * (self.a - 1) + [j] * self.a
        result = set()
        rows, cols = [], []
        for layer, count in zip(self.layers, counts):
            r = list(layer)
            c = [v + self.m for v in r[1:] + r[:1]]
            rows.append(r[:count])
            cols.append(c[:count])
            result.update(zip(r[count:], c[count:]))
        for ring, x in zip(self.rings, (i, j)):
            for u, v in zip(ring, ring[1:]):
                result.update(zip(rows[u][:x], cols[v][:x]))
                del rows[u][:x], cols[v][:x]
        assert len(result) == self.m
        assert {v for e in result for v in e} == set(range(2 * self.m))
        return sum(self.edge[e] for e in result)

    def realize(self, i, j, pins, banned):
        """Construct a perfect matching for the interior count box."""
        a, m = self.a, self.m
        assert all(self.s + 2 <= x <= a - self.s - 2 for x in (i, j))
        assert len(pins) + len(banned) <= self.s and not (pins & banned)
        used = {v for e in pins for v in e}
        assert len(used) == 2 * len(pins) and all(e in self.edge for e in pins | banned)
        totals = {(0, 0): 2 * a - i - j}
        for ring, x in zip(self.rings, (i, j)):
            totals.update({(u, u): a - x for u in ring[1:-1]})
            totals.update({(v, w): x for v, w in zip(ring, ring[1:])})
        for v, w in pins:
            totals[self.layer[v], self.layer[w - m]] -= 1
        rows = [[v for v in layer if v not in used] for layer in self.layers]
        cols = [[v for v in layer if m + v not in used] for layer in self.layers]
        result = pins.copy()
        for (u, v), q in sorted(totals.items()):
            assert q >= len(banned) + 2
            r, c = rows[u][:q], cols[v][:q]
            del rows[u][:q], cols[v][:q]
            shared = sorted(set(r) & set(c))
            r = shared + sorted(set(r) - set(shared))
            c = shared + sorted(set(c) - set(shared))
            for shift in range(1, q):
                pairs = {(r[t], m + c[(t + shift) % q]) for t in range(q)}
                if pairs.isdisjoint(banned):
                    result.update(pairs)
                    break
            else:
                raise AssertionError("no nonzero shift found")
        assert len(result) == m and {u for e in result for u in e} == set(range(2 * m))
        assert pins <= result and result.isdisjoint(banned)
        count = sum(self.edge[e] for e in result)
        assert count == a * i + (a + 1) * j
        return count


def check(s):
    g = Rings(s)
    a, k = g.a, g.k
    candidates = {a * i + (a + 1) * j for i in range(a + 1) for j in range(a + 1)}
    assert k not in candidates and {k - 1, k + 1} <= candidates
    assert g.unconstrained(0, a - 2) == k - 1
    assert g.unconstrained(a - 1, 0) == k + 1
    residuals = defaultdict(set)
    neighbors = [set() for _ in range(2 * g.m)]
    for (u, v), red in g.edge.items():
        neighbors[u].add(v)
        neighbors[v].add(u)
        diff = red - g.price[u] - g.price[v]
        if diff:
            residuals[diff].add((u, v))
    assert len({frozenset(n) for n in neighbors}) == 2 * g.m
    assert sum(g.price) == 0 and set(residuals) == {a, a + 1}
    for ring in g.rings:
        assert residuals[len(ring) - 1] == {
            (u, v + g.m) for u in g.layers[ring[-2]] for v in g.layers[0]
        }
    rng = Random(19 + s)
    edges = sorted(g.edge)
    cases = [(set(), set())]
    for p in range(s + 1):
        for pool in (edges, sorted(residuals[a]), [e for e in edges if g.edge[e] == 0]):
            used, pins = set(), set()
            while len(pins) < p:
                e = rng.choice(pool)
                if used.isdisjoint(e):
                    pins.add(e)
                    used.update(e)
            banned = set()
            while len(banned) < s - p:
                e = rng.choice(pool)
                if e not in pins:
                    banned.add(e)
            cases.append((pins, banned))
    for pins, banned in cases:
        counts = set()
        for u in range(s):
            i, j = s + 2 + u, 2 * s + 1 - u
            counts.add(g.realize(i, j, pins, banned))
            counts.add(g.realize(a - i, a - j, pins, banned))
        for side in ([z for z in counts if z < k], [z for z in counts if z > k]):
            assert len(side) == s and max(side) - min(side) == s - 1
            for mod in range(1, s + 1):
                assert any((z - k) % mod == 0 for z in side)
    print(
        f"s={s}, N={2 * g.m}, edges={len(edges)}, k={k}, "
        f"{len(cases)} pin/deletion cases, {2 * s * len(cases)} witnesses"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=int, metavar="S", help="print instance as JSON")
    args = parser.parse_args()
    if args.emit is None:
        for size in (2, 3, 4, 7):
            check(size)
    else:
        print(json.dumps(Rings(args.emit).instance()))
