"""General-graph matching spectra by the assignment span on the double cover.

See cut-covers.md. The parameter is computed before conditioning on integral
undirected matchings. On Birkhoff-von Neumann graphs it equals twice the
ordinary matching span. We never assume that an arbitrary graph is BvN.
"""
from collections import Counter, defaultdict

import networkx as nx

from cut_profiles import CutCover, assignment_network
from span_flow import assignment


def _perfect(graph):
    pairs = nx.max_weight_matching(graph, maxcardinality=True)
    if 2*len(pairs) != len(graph):
        return None
    return tuple(sorted(graph[u][v]["eid"] for u, v in pairs))


def _put(graph, u, v, eid):
    if not graph.has_edge(u, v):
        graph.add_edge(u, v, eid=eid)


def _double(edges):
    return tuple(arc for u, v, w in edges for arc in ((u, v, w), (v, u, w)))


def _placements(box, crossings, height, level, remaining):
    """Cover the free classes by individual exits or pairs at this level.

    One exit keeps a map from each possible lower vertex to an actual edge.
    Different free classes are disjoint and all their transversals work.
    """
    count = len(box)
    where = {v:i for i, cells in enumerate(box) for v in cells}
    internal = [dict() for _ in box]
    outgoing = [defaultdict(dict) for _ in box]
    for u, v, delta, cost, eid in crossings:
        if u not in where or delta > remaining:
            continue
        i = where[u]
        if level[v] == height:
            if v not in where or where[v] == i:
                continue
            a, b = sorted((i, where[v]))
            internal[a].setdefault((b, cost), eid)
        else:
            outgoing[i][level[v], cost].setdefault(v, eid)

    # Each branch has parameter-bounded fan-out. Magnitudes of the input
    # weights never determine the length of a loop.
    stack = [(frozenset(range(count)), (), (), 0, 0)]
    while stack:
        free, fixed, passed, drop, weight = stack.pop()
        if not free:
            yield fixed, passed, drop, weight
            continue
        i = min(free)
        rest = free-{i}
        for (l, c), endpoints in outgoing[i].items():
            d = height+l
            if drop+d <= remaining:
                packet = (l, tuple(sorted(endpoints.items())))
                stack.append((rest, fixed, passed+(packet,), drop+d, weight+c))
        for (j, c), eid in internal[i].items():
            if j in rest and drop+2*height <= remaining:
                stack.append((rest-{j}, fixed+(eid,), passed, drop+2*height, weight+c))


class CoverMatcher:
    """List distinct perfect matching weights and witnesses from original edges.

    Set compress=True to use the alternative parameter, the number of
    distinct totals on the bipartite double cover. This is intended for a
    small number of widely separated totals.
    """
    def __init__(self, n, edges, *, compress=False):
        if type(n) is not int or n < 0:
            raise ValueError("invalid number of vertices")
        self.n = n
        self.edges = tuple(tuple(e) for e in edges)
        self.stats = Counter()
        self.width = self.input_width = None
        full = nx.Graph()
        full.add_nodes_from(range(n))
        for eid, (u, v, w) in enumerate(self.edges):
            if (any(type(x) is not int for x in (u, v, w)) or u == v
                    or not (0 <= u < n and 0 <= v < n)):
                raise ValueError("expected loopless integer-weighted edges")
            _put(full, u, v, eid)
        self.initial = None if n % 2 else _perfect(full)
        if self.initial is None:
            return

        directed = _double(self.edges)
        low, high = assignment(n, directed), assignment(n, directed, -1)
        self.input_width = -high.value-low.value
        self.encoded = self.edges
        if compress and self.input_width:
            from few_totals import compressed
            model = compressed(n, directed)
            self.encoded = tuple((u, v, model.edges[2*i][2]+model.edges[2*i+1][2])
                                 for i, (u, v, w) in enumerate(self.edges))
            directed = _double(self.encoded)
            low, high = assignment(n, directed), assignment(n, directed, -1)
            if -high.value-low.value > 2*model.width:
                raise ArithmeticError("invalid symmetrized span")
        self.width = -high.value-low.value
        self.minimum = low.value
        a = tuple(p+q for p, q in zip(low.rows, low.cols))
        b = tuple(p+q for p, q in zip(high.rows, high.cols))
        self.level = tuple(-x-y for x, y in zip(a, b))
        if sum(self.level) != self.width:
            raise ArithmeticError("assignment dual totals disagree")
        self.layers = defaultdict(list)
        for i, value in enumerate(self.level):
            self.layers[abs(value)].append(i)
        self.order = tuple(sorted(self.layers.keys()-{0}, reverse=True))
        self.neutral = defaultdict(list)
        self.crossings = defaultdict(list)
        for eid, (u, v, w) in enumerate(self.encoded):
            if self.level[u] < self.level[v]:
                u, v = v, u
            d = self.level[u]+self.level[v]
            c = 2*w-a[u]-a[v]
            if not 0 <= c <= d:
                raise ArithmeticError("invalid slack pair")
            if d == 0:
                self.neutral[self.level[u]].append((u, v, eid))
            elif d <= self.width:
                self.crossings[self.level[u]].append((u, v, d, c, eid))

    def _frame(self, height, pending):
        graph = nx.Graph()
        graph.add_nodes_from(self.layers[height])
        row = {u for u in self.layers[height] if self.level[u] > 0}
        for u, v, eid in self.neutral[height]:
            _put(graph, u, v, eid)
        future = []
        for i, (signed, contacts) in enumerate(pending):
            if abs(signed) != height:
                future.append((signed, contacts))
                continue
            dummy = self.n+i
            if signed < 0:
                row.add(dummy)
            graph.add_node(dummy)
            for v, eid in contacts:
                _put(graph, dummy, v, eid)
        return graph, tuple(sorted(row)), tuple(future)

    def _boxes(self, graph, row, height):
        cols = sorted(set(graph)-set(row))
        deficit = len(row)-len(cols)
        if deficit < 0 or deficit > self.width*2:
            return
        if not deficit:
            if _perfect(graph) is not None:
                yield ()
            return
        pos = {u:i for i, u in enumerate(row)}
        adjacency = [[pos[x] for x in graph[y]] for y in cols]
        network = assignment_network(len(row), adjacency)
        if network is None:
            return
        active = {pos[u] for u, _, _, _, _ in self.crossings[height]}
        active.update(pos[v] for _, v, _, _, _ in self.crossings[height]
                      if self.level[v] == height)
        if len(active) < deficit:
            return
        self.stats["linkage_instances"] += 1
        self.stats["max_surplus"] = max(self.stats["max_surplus"], deficit)
        cover = CutCover(network, active, deficit)
        for box in cover.boxes(deficit):
            self.stats["boxes"] += 1
            yield tuple(tuple(row[i] for i in cell) for cell in box)

    def _lift(self, frames, result):
        chosen = list(result)
        used = {v for e in chosen for v in self.edges[e][:2]}
        for graph, internal in reversed(frames):
            chosen.extend(internal)
            used.update(v for e in internal for v in self.edges[e][:2])
            fill = _perfect(graph.subgraph(set(graph)-used))
            if fill is None:
                raise ArithmeticError("a box failed to lift")
            chosen.extend(fill)
            used.update(v for e in fill for v in self.edges[e][:2])
        if len(used) != self.n or 2*len(chosen) != self.n:
            raise ArithmeticError("invalid coverage on reconstruction")
        return tuple(sorted(chosen))

    def spectrum(self):
        if self.initial is None:
            return {}
        if self.width == 0:
            return {sum(self.edges[i][2] for i in self.initial): self.initial}
        # Frames are restored after the lower endpoints have been chosen.
        pending_states = [(0, (), (), 0, 0)]
        seen_weights = set()
        output = {}
        while pending_states:
            step, pending, frames, drop, cost = pending_states.pop()
            self.stats["nodes"] += 1
            if step == len(self.order):
                if drop != self.width or cost in seen_weights:
                    continue
                center, _, future = self._frame(0, pending)
                if future:
                    raise ArithmeticError("unprocessed lower obligations")
                self.stats["center_checks"] += 1
                match = _perfect(center)
                if match is None:
                    continue
                witness = self._lift(frames, match)
                if 2*sum(self.encoded[i][2] for i in witness) != cost+self.minimum:
                    raise ArithmeticError("recovered witness has wrong encoded cost")
                output.setdefault(sum(self.edges[i][2] for i in witness), witness)
                seen_weights.add(cost)
                continue
            h = self.order[step]
            graph, row, future = self._frame(h, pending)
            for box in self._boxes(graph, row, h):
                for fixed, passed, d, c in _placements(
                        box, self.crossings[h], h, self.level, self.width-drop):
                    self.stats["same_level_pairs"] += len(fixed)
                    self.stats["obligations"] += len(passed)
                    self.stats["positive_lower"] += sum(l > 0 for l, q in passed)
                    self.stats["negative_lower"] += sum(l < 0 for l, q in passed)
                    self.stats["central_lower"] += sum(l == 0 for l, q in passed)
                    pending_states.append((step+1, future+passed, frames+((graph, fixed),),
                                           drop+d, cost+c))
        if not output:
            raise ArithmeticError("lost the initial perfect matching")
        return output
