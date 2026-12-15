"""Deterministic representatives for linkable tuples in a single gammoid.

See gammoid.md. Vertices are 0,...,n-1. A query is an independent set Y.
A tuple extends Y when all entries and Y are different and are jointly
reachable by vertex-disjoint paths from the sources. Pairing is free.
The bounding functions are intentionally conservative.
"""
from collections import Counter, defaultdict
from itertools import combinations

from span_flow import linkage


def _check_vertex(v, n):
    if type(v) is not int or not 0 <= v < n:
        raise ValueError("vertex outside the graph")
    return v


def _limit(r, t, projected):
    """Maximum number of *nonempty* forbidden labels needed in the proof."""
    ordinary = 0
    bound = 0
    for size in range(1, t+1):
        p = r-size
        ordinary = (1 << p) - 1 + p*ordinary
        bound = ordinary + (3**(r+size)*bound if projected else 0)
    return bound


def _choose(signatures, budget, stats):
    """Indices preserving a first admissible row after forbidding labels.

    A row is admissible if its signature avoids the forbidden labels.
    The order encodes priority. Identical candidate sets reached at greater
    depth need not be visited twice.
    """
    if budget < 0:
        raise ValueError("negative budget")
    m = len(signatures)
    if m <= budget+1:
        return tuple(range(m))
    postings = defaultdict(int)
    for i, row in enumerate(signatures):
        for key in row:
            postings[key] |= 1 << i
    all_rows = (1 << m)-1
    pending = [(all_rows, 0)]
    seen = {}
    chosen = 0
    while pending:
        live, depth = pending.pop()
        if not live or live & ~chosen == 0 or seen.get(live, budget+1) <= depth:
            continue
        seen[live] = depth
        stats["search_nodes"] += 1
        stats["max_depth"] = max(stats["max_depth"], depth)
        if live.bit_count() <= budget-depth+1:
            # This entire subproblem fits in the remaining parameter budget.
            chosen |= live
            continue
        leading = live & -live
        chosen |= leading
        if depth == budget:
            continue
        i = leading.bit_length()-1
        children = {live & ~postings[s] for s in signatures[i]}
        # Try small children first. Sorting only affects deterministic order.
        for child in sorted(children, key=lambda x: (x.bit_count(), x), reverse=True):
            if child & ~chosen:
                pending.append((child, depth+1))
    return tuple(i for i in range(m) if chosen >> i & 1)


class Gammoid:
    def __init__(self, n, arcs, sources):
        if type(n) is not int or n < 0:
            raise ValueError("invalid number of vertices")
        self.n = n
        self.sources = frozenset(_check_vertex(x, n) for x in sources)
        self.arcs = tuple(sorted({(_check_vertex(x, n), _check_vertex(y, n))
                                  for x, y in arcs}))
        pred = [set() for _ in range(n)]
        for u, v in self.arcs:
            pred[v].add(u)
        self.predecessors = tuple(map(frozenset, pred))
        self.stats = Counter()
        self._cuts = {}
        self._menus = {}

    def _set(self, vertices):
        return frozenset(_check_vertex(v, self.n) for v in vertices)

    def boundary(self, vertices):
        """The source-nearest minimum vertex cut, i.e. boundary of the closure."""
        query = self._set(vertices)
        if query not in self._cuts:
            _, cut = linkage(range(self.n), self.arcs, self.sources, query)
            self.stats["flows"] += 1
            self._cuts[query] = tuple(cut)
        return self._cuts[query]

    def rank(self, vertices):
        return len(self.boundary(vertices))

    def extends(self, row, query=()):
        row, query = tuple(row), tuple(query)
        return self.rank(row+query) == len(row)+len(query)

    def closure(self, vertices):
        """Maximal minimum-boundary set, including all unreachable vertices."""
        blocked = set(self.boundary(vertices))
        unseen = set(range(self.n))
        todo = sorted(self.sources-blocked)
        unseen.difference_update(todo)
        successors = [[] for _ in range(self.n)]
        for u, v in self.arcs:
            successors[u].append(v)
        for u in todo:
            for v in successors[u]:
                if v in unseen and v not in blocked:
                    unseen.remove(v)
                    todo.append(v)
        return frozenset(unseen)

    def _menu(self, terminals, r):
        """Cut labels for one independent projection. See the growth lemma."""
        key = terminals, r
        if key in self._menus:
            return self._menus[key]
        k = len(terminals)
        todo, seen, labels = [terminals], set(), set()
        while todo:
            query = todo.pop()
            cut = self.boundary(query)
            # The same boundary describes exactly the same closed set.
            if cut in seen or len(cut) >= r:
                continue
            seen.add(cut)
            self.stats["menu_nodes"] += 1
            if len(cut) < k:
                raise ArithmeticError("the starting tuple must be independent")
            for deletion in combinations(cut, len(cut)-k+1):
                labels.add(frozenset(deletion))
            if len(cut)+1 < r:
                for x in cut:
                    if x not in self.sources:
                        # Replacing query by its boundary preserves its span.
                        todo.append(frozenset(cut) | self.predecessors[x])
                        self.stats["growth_steps"] += 1
        # A smaller deletion has the same obstruction whenever a larger one
        # could matter. Keep the inclusion-minimal certificates only.
        minimal = []
        for d in sorted(labels, key=lambda s: (len(s), sorted(s))):
            if not any(a <= d for a in minimal):
                minimal.append(d)
        self._menus[key] = tuple(minimal)
        return self._menus[key]

    def signature(self, row, budget=None):
        """Return (index subset, deletion set) labels for an independent tuple."""
        row = tuple(row)
        r = self._rank_budget(budget)
        if not 1 <= len(row) <= r or not self.extends(row):
            raise ValueError("an independent nonempty tuple within the budget is required")
        labels = set()
        for k in range(1, len(row)+1):
            for core in combinations(range(len(row)), k):
                points = frozenset(row[i] for i in core)
                for d in self._menu(points, r):
                    # Any lost subtuple obstructs all its supersets. One
                    # hidden query at a larger projection covers all of them.
                    rest = sorted(set(range(len(row)))-set(core))
                    for j in range(min(len(rest), r-k-len(d))+1):
                        for extra in combinations(rest, j):
                            labels.add((tuple(sorted(core+extra)), d))
        return tuple(sorted(labels, key=lambda p: (p[0], sorted(p[1]))))

    def _rank_budget(self, budget):
        if budget is None:
            return len(self.sources)
        if type(budget) is not int or budget < 0:
            raise ValueError("invalid rank budget")
        return min(budget, len(self.sources))

    def representatives(self, rows, budget=None, *, costs=None, projected=False):
        """Keep original row indices, preserving a minimum-cost extension.

        The query has size at most budget - tuple length. By default budget
        is the number of sources. With projected=True use the larger bound
        for arbitrary symbolic linear projections of the full source space.
        """
        rows = tuple(tuple(row) for row in rows)
        costs = (0,)*len(rows) if costs is None else tuple(costs)
        if len(costs) != len(rows):
            raise ValueError("expected one cost per tuple")
        if not rows:
            return ()
        r = self._rank_budget(budget)
        if projected and r != len(self.sources):
            raise ValueError("projection tests require the full source dimension")
        t = len(rows[0])
        for row in rows:
            self._set(row)
            if len(row) != t or t == 0:
                raise ValueError("tuples must be nonempty and equally long")
        if t > r:
            return ()
        order = sorted(range(len(rows)), key=lambda i: (costs[i], i))
        self.stats["input_tuples"] += len(rows)
        ids = []
        if t == 1:
            basis = []
            for i in order:
                if self.rank(basis+[rows[i][0]]) > len(basis):
                    basis.append(rows[i][0])
                    ids.append(i)
                    if len(basis) == r:
                        break
        else:
            flats = set()
            for i in order:
                cut = self.boundary(rows[i])
                if len(cut) != t:
                    self.stats["dependent"] += 1
                    continue
                if cut in flats:
                    self.stats["same_flat"] += 1
                    continue
                ids.append(i)
                flats.add(cut)
                if r == t:
                    break
            # A small input needs no search. Do not compute huge thresholds
            # for the untruncated full-rank case.
            if len(ids) > 1:
                limit = _limit(r, t, projected)
                if len(ids) > limit+1:
                    signatures = [self.signature(rows[i], r) for i in ids]
                    chosen = _choose(signatures, limit, self.stats)
                    ids = [ids[i] for i in chosen]
        self.stats["output_tuples"] += len(ids)
        return tuple(ids)
