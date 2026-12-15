"""Bipartite Exact Matching, parameterized by max weight minus min weight.

A direct implementation of the bounded candidate construction in span.md.
The constants grow quickly. No field arithmetic or symbolic rank tests.
Inputs are triples (row, column, integer weight). Return original edge IDs.
"""
from collections import Counter, defaultdict
from itertools import product

from span_flow import assignment, linkage, matching


def _limits(n, K, z, multi):
    """Required number of paths and simultaneous tests per side.

    Singletons are processed first. Cap the number of disjoint paths at
    2n+1. When that cap binds, even an unfiltered nontrivial string must
    give a cut. Intermediate powers are capped before they can grow large.
    """
    d = K//2 if multi else 1
    B = z+2*K
    m = 1
    for _ in range(d):
        m = 1+B*pow(m, K)
        if m > 2*n:
            return 2*n+1, 1
    return m, m**K if d > 1 else 1


def _chains(kinds):
    """A string names consecutive descending level pairs, ignoring any linkages."""
    start = defaultdict(list)
    for i, (h, _, _) in enumerate(kinds):
        start[h].append(i)
    results = [(i,) for i in range(len(kinds))]
    for p in results:
        for j in start[kinds[p[-1]][1]]:
            results.append(p+(j,))
    return tuple(results)


def _flat_entries(family, domain):
    blocked = set()
    for vals in family:
        blocked.update(vals)
    return tuple(e for e in domain if e not in blocked)


def _normalize(sets):
    """Store projections of spans to domain IDs. Identical flats can coexist."""
    return tuple(sorted(sets))


class SpanMatcher:
    def __init__(self, n, edges):
        if not isinstance(n, int) or n < 0:
            raise ValueError("invalid order")
        self.n = n
        self.edges = tuple(tuple(e) for e in edges)
        for i, j, w in self.edges:
            if (not isinstance(i, int) or not isinstance(j, int) or
                    not 0 <= i < n or not 0 <= j < n or not isinstance(w, int)):
                raise ValueError("expected zero-based edges and integer weights")
        self.stats = Counter()
        self.rank_cache = {}
        self.low = assignment(n, self.edges)
        if self.low is None:
            self.high, self.width = None, None
            return
        self.high = assignment(n, self.edges, -1)
        self.width = -self.high.value-self.low.value
        h = tuple(-x-y for x, y in zip(self.low.rows, self.high.rows))
        g = tuple(x+y for x, y in zip(self.low.cols, self.high.cols))
        self.level = h+g

        # A level interval (g,h] consumes h-g units of the total width.
        # Store only the distinct heights, even when weights are in binary.
        levels = sorted(set(self.level))
        self.load = {x: sum(a >= x for a in h)-sum(b >= x for b in g) for x in levels}
        self.active = tuple(x for x in levels if self.load[x])
        self.within = defaultdict(dict)
        kinds = defaultdict(list)
        for idx, (i, j, w) in enumerate(self.edges):
            d = h[i]-g[j]
            c = w-self.low.rows[i]-self.low.cols[j]
            if not 0 <= c <= d:
                raise ArithmeticError("invalid dual slacks")
            if d == 0:
                self.within[i].setdefault(j, idx)
            elif d <= self.width and all(self.load[x] for x in levels if g[j] < x <= h[i]):
                kinds[h[i], g[j], c].append(idx)
        self.kinds = {key: tuple(kinds[key]) for key in sorted(kinds)}
        self.cross = {key: tuple(x for x in self.active if key[1] < x <= key[0])
                      for key in self.kinds}
        self.kind_of = {e: key for key, ids in self.kinds.items() for e in ids}
        left, right = matching(range(n), self.within)
        self.col = tuple(right.get(j, n+j) for j in range(n))
        self.vertices = frozenset(range(n)).union(self.col)
        self.sources = frozenset(set(range(n))-left.keys())
        self.sinks = frozenset(v for v in self.col if v >= n)
        self.anchors = self.sources | self.sinks
        self.arcs = tuple(sorted({(i, self.col[j]) for i, nbr in self.within.items()
                                  for j in nbr if i != self.col[j]}))

    def tail(self, e):
        return self.edges[e][0]

    def head(self, e):
        return self.col[self.edges[e][1]]

    def patterns(self, target):
        """Multisets of kinds satisfying all threshold equalities."""
        if self.width is None or (target is not None and
                                  not self.low.value <= target <= -self.high.value):
            return
        by_level = defaultdict(list)
        for key in self.kinds:
            for x in self.cross[key]:
                by_level[x].append(key)
        have = Counter(self.load)
        stack = [((), have, None if target is None else target-self.low.value)]
        while stack:
            p, demand, cost = stack.pop()
            if not any(demand.values()):
                if cost in (None, 0) and self._balanced(p):
                    yield p
                continue
            # Any feasible next edge spanning the highest positive threshold
            # must start at that height. Sort ties to avoid repetitions.
            x = max(k for k, value in demand.items() if value > 0)
            for key in reversed(by_level[x]):
                h, g, c = key
                if (h != x or (cost is not None and c > cost) or
                        (p and p[-1][0] == h and key < p[-1])):
                    continue
                if p.count(key) >= len(self.kinds[key]):
                    continue
                cutset = self.cross[key]
                if any(demand[z] == 0 for z in cutset):
                    continue
                new = demand.copy()
                for z in cutset:
                    new[z] -= 1
                stack.append((p+(key,), new, None if cost is None else cost-c))

    def _balanced(self, pattern):
        if len(self.sources) > len(pattern) or len(self.sinks) > len(pattern):
            return False
        rows = Counter(self.level[v] for v in self.sources)
        cols = Counter(self.level[v] for v in self.sinks)
        for h, g, _ in pattern:
            rows[g] += 1
            cols[h] += 1
        return rows == cols

    def _complete(self, chosen):
        rows = {self.edges[e][0] for e in chosen}
        cols = {self.edges[e][1] for e in chosen}
        if len(rows) != len(chosen) or len(cols) != len(chosen):
            return None
        needed = [i for i in range(self.n) if i not in rows]
        graph = {i: [j for j in self.within.get(i, ()) if j not in cols] for i in needed}
        full, _ = matching(needed, graph)
        if len(full) != len(needed):
            return None
        return tuple(sorted(tuple(chosen)+tuple(self.within[i][j] for i, j in full.items())))

    def _rank(self, side, ids, Z):
        endpoints = frozenset(self.tail(e) if side == 0 else self.head(e) for e in ids)
        key = side, endpoints, Z
        if key not in self.rank_cache:
            self.stats["rank_queries"] += 1
            a, b = (Z, endpoints) if side == 0 else (endpoints, Z)
            self.rank_cache[key] = len(linkage(self.vertices, self.arcs, a, b)[0])
        return self.rank_cache[key]

    def _flat(self, side, fixed, domain, Z):
        """IDs in the span of the chosen endpoint vectors."""
        r = self._rank(side, fixed, Z)
        return tuple(e for e in domain if self._rank(side, fixed+(e,), Z) == r)

    def _lanes(self, path, pattern, domains, Z):
        """Pack disjoint interiors. The first tail and last head are free."""
        if len(path) == 1:
            return tuple((e,) for e in domains[path[0]][:1]), ()
        first, last = {}, {}
        for e in domains[path[0]]:
            first.setdefault(self.head(e), e)
        for e in domains[path[-1]]:
            last.setdefault(self.tail(e), e)
        places = {pattern[i][1] for i in path[:-1]}
        free = {v for v in self.vertices-Z if self.level[v] in places}
        links = {}
        for slot in path[1:-1]:
            for e in domains[slot]:
                links.setdefault((self.tail(e), self.head(e)), e)
        paths, cut = linkage(free, self.arcs+tuple(links), first, last)
        self.stats["packings"] += 1
        results = []
        for p in paths:
            marked = [first[p[0]]]
            marked.extend(links[u, v] for u, v in zip(p, p[1:]) if (u, v) in links)
            marked.append(last[p[-1]])
            if tuple(self.kind_of[e] for e in marked) != tuple(pattern[h] for h in path):
                raise ArithmeticError("bad string routing")
            results.append(tuple(marked))
        return tuple(results), cut

    def _lists(self, path, pattern, domains, Z, pools, m, H):
        """Collect representative choices or return a cover by smaller states.

        A side holds the spans already known to be killed by hypothetical
        functionals. Instantiating a fresh empty span is done lazily.
        """
        left, right = path[0], path[-1]
        single = left == right
        if single:
            if len(domains[left]) <= 2*len(Z):
                pools[left].update(domains[left])
                return None
            m, H = 1, 1
        else:
            full, cut = self._lanes(path, pattern, domains, Z)
            if not full:
                return None
            if len(full) < m:
                self.stats["anchor_splits"] += 1
                return [(domains, Z.union(cut))]
        # The zero vector cannot pass a nonzero evaluation. It has to be
        # kept as its own branch when a cut is used to shrink the domains.
        blocked = tuple((self._flat(s, (), domains[i], Z),)
                        for s, i in enumerate((left, right)))
        todo, visited = [blocked], set()
        while todo:
            F = todo.pop()
            if F in visited:
                continue
            visited.add(F)
            A = _flat_entries(F[0], domains[left])
            B = _flat_entries(F[1], domains[right])
            if not A or not B:
                continue
            restricted = list(domains)
            restricted[left] = A
            restricted[right] = tuple(e for e in B if e in A) if single else B
            lanes, cut = self._lanes(path, pattern, restricted, Z)
            if single and not lanes:
                continue
            if len(lanes) < m:
                # Every endpoint not in the outside child lies in one of
                # these proper flats. No branch edits the input graph.
                self.stats["flat_splits"] += 1
                sub = [(tuple(restricted), Z.union(cut))]
                for s, i in enumerate((left, right)):
                    for flat in sorted(set(F[s])):
                        if flat:
                            child = list(domains)
                            child[i] = flat
                            sub.append((tuple(child), Z))
                return sub

            lanes = lanes[:m]
            self.stats["stored_lists"] += 1
            if not single:
                self.stats["robust_lists"] += 1
            for lane in lanes:
                for index, e in zip(path, lane):
                    pools[index].add(e)
            for s, i in enumerate((left, right)):
                at = 0 if s == 0 else -1
                zero = blocked[s][0]
                # Equal projections can share the search step. Preserve
                # multiplicities of active constraints, omitting empty slots.
                old = tuple(f for f in F[s] if f != zero)
                options = list(sorted(set(old)))
                if len(old) < H:
                    options.append(zero)
                for e in sorted({lane[at] for lane in lanes}):
                    for flat in options:
                        enlarged = self._flat(s, flat+(e,), domains[i], Z)
                        if len(enlarged) == len(domains[i]):
                            continue
                        current = list(old)
                        if flat != zero:
                            current.remove(flat)
                        current.append(enlarged)
                        child = list(F)
                        child[s] = _normalize(current)
                        todo.append(tuple(child))
        return None

    def _search(self, pattern):
        self.rank_cache.clear()
        initial = tuple(self.kinds[key] for key in pattern)
        strings = _chains(pattern)
        K = len(initial)
        pending = [(initial, self.anchors)]
        while pending:
            domains, Z = pending.pop()
            self.stats["nodes"] += 1
            self.stats["peak_anchors"] = max(self.stats["peak_anchors"], len(Z))
            pools = [set() for _ in pattern]
            m, H = _limits(self.n, K, len(Z), K >= 4)
            for path in sorted(strings, key=len, reverse=True):
                children = self._lists(path, pattern, domains, Z, pools, m, H)
                if children is not None:
                    pending.extend(children)
                    break
            else:
                self.stats["leaves"] += 1
                self.stats["max_pool"] = max([self.stats["max_pool"]]+list(map(len,pools)))
                self.stats["pruned"] += sum(len(domains[i])-len(A) for i, A in enumerate(pools))
                for choice in product(*(sorted(v) for v in pools)):
                    self.stats["tried"] += 1
                    solution = self._complete(choice)
                    if solution is not None:
                        return solution
        return None

    def spectrum(self):
        """All attainable values, without scanning the intervals of impossible weights."""
        self.stats.clear()
        if self.width is None:
            return {}
        result = {self.low.value: self.low.ids, -self.high.value: self.high.ids}
        for pattern in self.patterns(None):
            value = self.low.value+sum(c for _, _, c in pattern)
            if value in result:
                continue
            self.stats["patterns"] += 1
            witness = self._search(pattern)
            if witness is not None:
                result[value] = witness
        return result

    def find(self, target, *, endpoints=True):
        """Return a witness or None. Use endpoints=False to exercise the search."""
        self.stats.clear()
        if not isinstance(target, int):
            raise ValueError("target must be integral")
        if self.width is None or not self.low.value <= target <= -self.high.value:
            return None
        if endpoints and target in (self.low.value, -self.high.value):
            return self.low.ids if target == self.low.value else self.high.ids
        for pattern in self.patterns(target):
            self.stats["patterns"] += 1
            witness = self._search(pattern)
            if witness is not None:
                if len(witness) != self.n or sum(self.edges[e][2] for e in witness) != target:
                    raise ArithmeticError("bad matching weight")
                return witness
        return None
