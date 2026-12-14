"""Perfect matchings after deletions in a constant-sum general graph.

See holes.md. Edge identities are input positions. A zero modulus means
ordinary integer sums. Use small weights or a small modulus for the
pseudopolynomial guarantee. The exponent depends on the number of holes.
"""
from collections import Counter, defaultdict
from itertools import combinations, product

import networkx as nx


_ZERO = {0: frozenset()}


class NotConstant(ValueError):
    """Two perfect matchings in the original graph have different sums."""


def _plus(left, right, norm):
    out = {}
    for x, a in left.items():
        for y, b in right.items():
            out.setdefault(norm(x+y), a | b)
    return out


def _value(edges, ids, norm):
    return norm(sum(edges[e][2] for e in ids))


def _single(edges, ids, norm):
    return {_value(edges, ids, norm): frozenset(ids)}


def _graph(vertices, edges):
    graph = nx.Graph()
    graph.add_nodes_from(sorted(vertices))
    for e, (u, v, _) in edges.items():
        if u in vertices and v in vertices:
            graph.add_edge(u, v, index=e)
    return graph


def _pm(vertices, edges):
    if len(vertices) % 2:
        return None
    g = _graph(vertices, edges)
    pairs = nx.max_weight_matching(g, maxcardinality=True)
    if 2*len(pairs) != len(vertices):
        return None
    return frozenset(g[u][v]["index"] for u, v in pairs)


def _small(vertices, edges):
    if not vertices:
        yield frozenset()
        return
    x = min(vertices)
    for e, (u, v, _) in edges.items():
        if x in (u, v) and u in vertices and v in vertices:
            for m in _small(vertices - {u, v}, edges):
                yield m | {e}


def _check_brick(vertices, edges, norm):
    if len(vertices) <= 10:
        if len({_value(edges, m, norm) for m in _small(vertices, edges)}) != 1:
            raise NotConstant("inconsistent small brick")
        return
    # A non-Petersen brick has the full integral degree-zero lattice.
    # Test its annihilator, without dividing by 2 in the label group.
    g = _graph(vertices, edges)
    start = min(vertices)
    sign, shift = {start: 1}, {start: 0}
    for u, v in nx.bfs_edges(g, start):
        shift[v] = norm(edges[g[u][v]["index"]][2]-shift[u])
        sign[v] = -sign[u]
    odd = set()
    for u, v, w in edges.values():
        diff = norm(w-shift[u]-shift[v])
        if sign[u] != sign[v]:
            if diff:
                raise NotConstant("nonzero even chord")
        else:
            odd.add(norm(diff*sign[u]))
    if len(odd) > 1:
        raise NotConstant("inconsistent odd chords")


def _split(vertices, edges):
    g = _graph(vertices, edges)
    best = None
    for u, v in combinations(sorted(vertices), 2):
        parts = list(nx.connected_components(g.subgraph(vertices - {u, v})))
        if len(parts) > 1:
            a = min(parts, key=len)
            if best is None or len(a) < len(best[0]):
                best = frozenset(a), u, v
                if len(a) == 2:
                    break
    return best


class _Bicritical:
    """Peel off smallest shores of 2-separations. Keep all virtual edges."""

    def __init__(self, vertices, edges, norm):
        self.steps = []
        self.norm = norm
        self.original = edges
        while (cut := _split(vertices, edges)) is not None:
            a, u, v = cut
            block = a | {u, v}
            inside = {e: t for e, t in edges.items() if t[0] in a or t[1] in a}
            m0, m1 = _pm(a, inside), _pm(block, inside)
            assert m0 is not None and m1 is not None
            cost = norm(_value(inside, m1, norm)-_value(inside, m0, norm))
            key = -len(self.steps)-1
            virtual = {key: (u, v, cost)}
            _check_brick(block, inside | virtual, norm)
            self.steps.append((key, a, u, v, inside))
            vertices = vertices - a
            edges = {e: t for e, t in edges.items() if e not in inside} | virtual
        _check_brick(vertices, edges, norm)
        self.last = vertices, edges

    def _solve_piece(self, size, target, edges, options, dirty):
        # A clean virtual edge is a binary choice. Only dirty edges can
        # occupy exactly one endpoint. Their represented interiors are disjoint.
        exceptional = sorted(dirty.intersection(edges))
        usable = {e: t for e, t in edges.items() if e not in dirty}
        out = {}
        for pattern in product(*(options[e] for e in exceptional)):
            vs = target
            extra = _ZERO
            for e, ends in zip(exceptional, pattern):
                if not ends <= vs:
                    break
                vs = vs - ends
                extra = _plus(extra, options[e][ends], self.norm)
            else:
                if size <= 10:
                    candidates = _small(vs, usable)
                else:
                    one = _pm(vs, usable)
                    candidates = [] if one is None else [one]
                for match in candidates:
                    ids = frozenset(e for e in match if e >= 0)
                    for e, (u, v, _) in usable.items():
                        if e < 0:
                            ends = frozenset((u, v)) if e in match else frozenset()
                            piece, = options[e][ends].values()
                            ids = ids | piece
                    out.update(_plus(extra, _single(self.original, ids, self.norm), self.norm))
        return out

    def table(self, holes):
        options, dirty = {}, set()
        for key, a, u, v, edges in self.steps:
            options[key] = {}
            if holes.intersection(a) or dirty.intersection(edges):
                dirty.add(key)
            for ends in (frozenset(), frozenset({u}), frozenset({v}), frozenset({u, v})):
                tab = self._solve_piece(len(a)+2, (a-holes) | ends, edges, options, dirty)
                if tab:
                    options[key][ends] = tab
        v, e = self.last
        return self._solve_piece(len(v), v-holes, e, options, dirty)


def _barrier(vertices, edges):
    """Empty for bicritical graphs. Otherwise all remaining parts are odd."""
    g = _graph(vertices, edges)
    for u in sorted(vertices):
        rest = vertices - {u}
        exposed = {v for v in rest if _pm(rest-{v}, edges) is not None}
        if exposed == rest:
            continue
        # Gallai-Edmonds on G-u, whose deficiency is exactly one.
        neighbors = {y for x in exposed for y in g[x]} - exposed - {u}
        result = {u} | neighbors
        for comp in nx.connected_components(g.subgraph(rest - exposed - neighbors)):
            nested = _barrier(frozenset(comp), edges)
            result.update(nested or {min(comp)})
        assert len(result) >= 2
        return result
    return set()


def _potential(d, fixed, edges):
    ordinary_pins = sum(d[edges[e][0]] == d[edges[e][1]] == 1 for e in fixed)
    return sum(abs(v-1) for v in d.values()) + ordinary_pins


class _Node:
    def __init__(self, vertices, edges, norm, stats):
        self.v, self.e, self.norm, self.stats = vertices, edges, norm, stats
        self.memo = {}
        self.ref = _pm(vertices, edges)
        if self.ref is None:
            raise ValueError("original graph must have a perfect matching")
        self.x = _barrier(vertices, edges)
        if not self.x:
            self.leaf = _Bicritical(vertices, edges, norm)
            stats["bicritical"] += 1
            stats["two_cuts"] += len(self.leaf.steps)
            return
        stats["barriers"] += 1
        g = _graph(vertices, edges)
        parts = list(nx.connected_components(g.subgraph(vertices-self.x)))
        assert len(parts) == len(self.x)
        self.part, self.diag = {}, {}
        for e in self.ref:
            u, v, _ = edges[e]
            if v in self.x:
                u, v = v, u
            if u in self.x:
                self.part[u] = frozenset(next(p for p in parts if v in p))
                self.diag[u] = e
        self.owner = {p: i for i, comp in self.part.items() for p in comp}
        self.arc, self.inner, self.xx = {}, defaultdict(dict), set()
        self.into = {i: [] for i in self.x}
        digraph = nx.DiGraph()
        for e, (u, v, w) in edges.items():
            if v in self.x:
                u, v = v, u
            if v in self.x:
                self.xx.add(e)
            elif u in self.x:
                i = self.owner[v]
                self.arc[e] = u, i, v
                self.into[i].append(e)
                digraph.add_edge(u, i)
            else:
                self.inner[self.owner[u]][e] = (u, v, w)

        dag = nx.condensation(digraph)
        self.order = [frozenset(dag.nodes[t]["members"]) for t in nx.topological_sort(dag)]
        self.scc = {i: comp for comp in self.order for i in comp}
        self.marker = min(vertices)-1
        self.fill, self.child, self.cost, self.allowed = {}, {}, {}, set()
        self.inside = defaultdict(list)
        self.outgoing = defaultdict(list)
        for i, part in self.part.items():
            sub = self.inner[i].copy()
            for e in self.into[i]:
                x, _, p = self.arc[e]
                if self.scc[x] != self.scc[i]:
                    self.outgoing[x].append(e)
                    continue
                self.allowed.add(e)
                self.inside[x].append(e)
                m = _pm(part - {p}, self.inner[i])
                assert m is not None
                self.fill[e] = m | {e}
                b = _value(edges, m, norm)
                sub[e] = self.marker, p, norm(-b)
                self.cost[e] = norm(edges[e][2]+b)
            child = _Node(part | {self.marker}, sub, norm, stats)
            if _value(sub, child.ref, norm) != 0:
                raise NotConstant("different costs for a portal")
            self.child[i] = child

        # In each strong component the adjusted costs must telescope.
        for block in self.order:
            root = min(block)
            todo, potential = [root], {root: 0}
            while todo:
                x = todo.pop()
                for e in self.inside[x]:
                    _, y, _ = self.arc[e]
                    new = norm(potential[x]+self.cost[e]-self.cost[self.diag[x]])
                    if y not in potential:
                        potential[y] = new
                        todo.append(y)
                    elif potential[y] != new:
                        raise NotConstant("nonconstant assignment costs")
            assert potential.keys() == block

    def solve(self, d, fixed):
        key = tuple(sorted((v, k) for v, k in d.items() if k != 1)), frozenset(fixed)
        if key in self.memo:
            return self.memo[key]
        count = Counter(x for e in fixed for x in self.e[e][:2])
        if any(b < 0 or count[x] > b or (b > 1 and count[x] != b) for x, b in d.items()):
            return {}
        cost = _potential(d, fixed, self.e)
        self.stats["peak"] = max(cost, self.stats["peak"])
        self.stats["states"] += 1
        if sum(d.values()) % 2:
            result = {}
        elif all(k == 1 for k in d.values()):
            m = self.ref if not fixed else _pm(self.v-count.keys(), self.e)
            result = {} if m is None else _single(self.e, m | fixed, self.norm)
        elif not self.x:
            holes = frozenset(v for v, k in d.items() if not k or count[v])
            result = _plus(self.leaf.table(holes), _single(self.e, fixed, self.norm), self.norm)
        else:
            result = self._barrier_table(d, fixed, count, cost)
        self.memo[key] = result
        return result

    def _internal(self, rows, cols):
        """One assignment inside a strong component, including all fillings."""
        if len(rows) != len(cols):
            return None
        if not rows:
            return frozenset()
        g = nx.Graph()
        for x in sorted(rows):
            for e in self.inside[x]:
                i = self.arc[e][1]
                if i in cols:
                    g.add_edge((0, x), (1, i), index=e)
        m = nx.max_weight_matching(g, maxcardinality=True)
        if len(m) != len(rows):
            return None
        return frozenset().union(*(self.fill[g[x][i]["index"]] for x, i in m))

    def _ordinary(self, rows, cols):
        """Process unexceptional columns in topological order. Store only
        future columns already occupied, the sum and one witness per sum.
        """
        if len(rows) != len(cols):
            return {}
        values = {frozenset(): _ZERO}
        for block in self.order:
            nxt = defaultdict(dict)
            here = rows & block
            for used, prior in values.items():
                want = (cols & block)-used
                export = len(here)-len(want)
                if not 0 <= export <= len(here):
                    continue
                possible = [x for x in sorted(here) if self.outgoing[x]]
                for send in combinations(possible, export):
                    ids = self._internal(here-set(send), want)
                    if ids is None:
                        continue
                    local = _plus(prior, _single(self.e, ids, self.norm), self.norm)
                    for cross in product(*(self.outgoing[x] for x in send)):
                        targets = frozenset(self.arc[e][1] for e in cross)
                        if len(targets) != export or not targets <= cols-used:
                            continue
                        joined = local
                        for e in cross:
                            _, i, p = self.arc[e]
                            obj = self.child[i]
                            sub = obj.solve({v: int(v not in (p, self.marker)) for v in obj.v},
                                            frozenset())
                            part = _plus(sub, _single(self.e, [e], self.norm), self.norm)
                            joined = _plus(joined, part, self.norm)
                            self.stats["cross"] += 1
                        if joined:
                            nxt[(used-block) | targets].update(joined)
            values = nxt
            if not values:
                break
        return values.get(frozenset(), {})


    def _column(self, i, chosen, d, fixed, budget, deficit):
        """Return the lifted table and, on a tight budget, the whole
        strong component that was refilled to realize the chosen weight.
        """
        allowed = chosen & self.allowed
        lost = chosen - allowed
        child = self.child[i]
        demand = {v: d[v] for v in self.part[i]}
        demand[self.marker] = len(allowed)
        for e in lost:
            demand[self.arc[e][2]] -= 1
        if min(demand.values()) < 0 or sum(abs(v-1) for v in demand.values()) > deficit:
            return {}, frozenset()
        pins = (fixed & self.inner[i].keys()) | allowed
        if len(allowed) > 1:
            self.stats["multiple"] += 1
        if _potential(demand, pins, child.e) <= budget:
            sub = child.solve(demand, frozenset(pins))
            return {_value(self.e, ids | lost, self.norm): ids | lost for ids in sub.values()}, frozenset()

        # The only possible overrun in a feasible branch is a new unit
        # pin on the unique internally assigned edge of this column.
        if len(allowed) != 1 or allowed & fixed:
            return {}, frozenset()
        pins = frozenset(pins - allowed)
        if _potential(demand, pins, child.e) > budget:
            return {}, frozenset()
        block = self.scc[i]
        sub = child.solve(demand, pins)
        self.stats["free_port"] += 1
        out = {}
        for ids in sub.values():
            e, = ids & self.allowed
            x = self.arc[e][0]
            rest = self._internal(block-{x}, block-{i})
            assert rest is not None
            whole = ids | rest | lost
            out[_value(self.e, whole, self.norm)] = whole
        return out, block

    def _barrier_table(self, d, fixed, count, budget):
        assert all(d[x] <= 1 for x in self.x)
        deficit = sum(abs(k-1) for k in d.values())
        active = {x for x in self.x if d[x]}
        mandatory = {i for i, part in self.part.items()
                     if any(d[v] != 1 or count[v] for v in part)}
        optional = sorted(self.x - mandatory)
        xx_pins = self.xx & fixed
        forced = self.arc.keys() & fixed
        out = {}
        # At most deficit/2 rows can be paired to one another. The same
        # bound holds for otherwise clean columns receiving three or more.
        for number in range(len(xx_pins), deficit//2 + 1):
            for add in combinations(sorted(self.xx-xx_pins), number-len(xx_pins)):
                xx = frozenset(xx_pins.union(add))
                endpoints = {x for e in xx for x in self.e[e][:2]}
                if len(endpoints) != 2*number or not endpoints <= active:
                    continue
                rows = active - endpoints
                for extra in range(min(len(optional), deficit//2) + 1):
                    for multiple in combinations(optional, extra):
                        special = mandatory.union(multiple)
                        cols = self.x - special
                        n = len(rows)-len(cols)
                        if n < len(forced) or n < 3*extra:
                            continue
                        candidates = [e for i in sorted(special) for e in self.into[i]
                                      if self.arc[e][0] in rows and e not in fixed]
                        for other in combinations(candidates, n-len(forced)):
                            selected = frozenset(forced.union(other))
                            taken = {self.arc[e][0] for e in selected}
                            if len(taken) != n or not taken <= rows:
                                continue
                            ports = Counter(self.arc[e][2] for e in other)
                            if any(ports[v]+count[v] > d[v] for v in ports):
                                continue
                            groups = defaultdict(set)
                            for e in selected:
                                groups[self.arc[e][1]].add(e)
                            if any(len(groups[i]) < 3 for i in multiple):
                                continue
                            table = _single(self.e, xx, self.norm)
                            r, c = rows - taken, cols
                            for i in sorted(special):
                                addend, block = self._column(i, frozenset(groups[i]), d, fixed,
                                                            budget, deficit)
                                if not addend:
                                    break
                                if block:
                                    # All of this block except i is clean, and its
                                    # rows other than the guessed one must be free.
                                    src = {self.arc[e][0] for e in groups[i] & self.allowed}
                                    if not block-src <= r or not block-{i} <= c:
                                        break
                                    r, c = r-block, c-block
                                table = _plus(table, addend, self.norm)
                            else:
                                out.update(_plus(table, self._ordinary(r, c), self.norm))
        return out


class ConstantGraph:
    """Check the constant-sum hypothesis once and answer deletion queries.

    The graph has vertices range(n). Edges are triples (u,v,w). A query
    returns {sum: frozenset(input_edge_ids)}, empty if infeasible.
    """
    def __init__(self, n, edges, modulus=0):
        if not isinstance(n, int) or n < 0 or not isinstance(modulus, int) or modulus < 0:
            raise ValueError("nonnegative n and modulus required")
        norm = (lambda w: w % modulus) if modulus else (lambda w: w)
        self.stats = Counter()
        self.vertices = frozenset(range(n))
        self.edges = {}
        for e, (u, v, w) in enumerate(edges):
            if u == v or any(not isinstance(x, int) for x in (u, v, w)):
                raise ValueError("integer labels, integer endpoints and no loops required")
            if u not in self.vertices or v not in self.vertices:
                raise ValueError("endpoint out of range")
            self.edges[e] = u, v, norm(w)
        self.root = _Node(self.vertices, self.edges, norm, self.stats)
        self.baseline = _value(self.edges, self.root.ref, norm)

    def delete(self, vertices):
        holes = frozenset(vertices)
        if not holes <= self.vertices:
            raise ValueError("hole outside the graph")
        d = {v: int(v not in holes) for v in self.vertices}
        table = self.root.solve(d, frozenset())
        for w, ids in table.items():
            assert _value(self.edges, ids, self.root.norm) == w
            assert Counter(x for e in ids for x in self.edges[e][:2]) == Counter(self.vertices-holes)
        return dict(table)


def spectrum(n, edges, modulus=0, max_deleted=None):
    """Try even deletions in increasing size until the remainder has a
    perfect matching and all such matchings have the same label.

    Return (deleted_set, {sum: witness}). Return (empty, {}) if the input
    has no perfect matching. None means the search bound was insufficient.
    If no bound is given the search is exact but can be exponential.
    """
    if not isinstance(n, int) or n < 0 or not isinstance(modulus, int) or modulus < 0:
        raise ValueError("nonnegative n and modulus required")
    if max_deleted is not None and (not isinstance(max_deleted, int) or max_deleted < 0):
        raise ValueError("nonnegative bound required")
    limit = n if max_deleted is None else min(max_deleted, n)
    norm = (lambda w: w % modulus) if modulus else (lambda w: w)
    ids = dict(enumerate(edges))
    vertices = frozenset(range(n))
    for u, v, w in ids.values():
        if any(not isinstance(x, int) for x in (u, v, w)) or u == v or u not in vertices or v not in vertices:
            raise ValueError("invalid edge")
    if _pm(vertices, ids) is None:
        return frozenset(), {}
    for size in range(0, limit+1, 2):
        for active in combinations(range(n), size):
            active = frozenset(active)
            rest = vertices - active
            keep = {e: t for e, t in ids.items() if t[0] in rest and t[1] in rest}
            if _pm(rest, keep) is None:
                continue
            try:
                h = _Node(rest, keep, norm, Counter())
            except NotConstant:
                continue
            total = {}
            incident = sorted(ids.keys()-keep.keys())
            for nc in range(size//2, size+1):
                for ext in combinations(incident, nc):
                    used = frozenset(x for e in ext for x in ids[e][:2])
                    if not active <= used or len(used) != 2*nc:
                        continue
                    d = {v: int(v not in used) for v in rest}
                    part = h.solve(d, frozenset())
                    total.update(_plus(part, _single(ids, ext, norm), norm))
            return active, total
    return None
