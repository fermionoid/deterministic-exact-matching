"""Exact sums on odd factor-critical blocks attached to a stable set.

Each internal edge uv must have twice its weight equal to p[u]+p[v].
Each external edge xv into block i must have twice its weight equal to
p[x]+p[v]+price[i]. Potentials and prices are recovered and checked.
See cut-covers.md for the all-omissions test and the colorful Hall argument.
"""
from collections import Counter, defaultdict
from itertools import combinations, product

import networkx as nx

from cut_profiles import CutCover, assignment_network, bit_masks, independent
from span_flow import matching


def _perfect(g):
    selected = nx.max_weight_matching(g, maxcardinality=True)
    if 2*len(selected) != len(g):
        return None
    return tuple(sorted(g[u][v]["eid"] for u, v in selected))


def _potentials(rows, adj):
    """Integer solutions to p[u]+p[v]=w, with even w."""
    out = {}
    for root in rows:
        if root in out:
            continue
        # Within a connected component p[v] = sign[v]*z + b[v].
        sign = {root: 1}
        b = {root: 0}
        z = None
        queue = [root]
        for u in queue:
            for v, weight in adj[u]:
                if v not in sign:
                    sign[v], b[v] = -sign[u], weight-b[u]
                    queue.append(v)
                else:
                    a, c = sign[u]+sign[v], weight-b[u]-b[v]
                    if a and z is None:
                        z = c//a
                    if c != a*(z or 0):
                        raise ValueError("inconsistent vertex potentials or block prices")
        out.update({u:sign[u]*(z or 0)+b[u] for u in queue})
    return out


def _all_omissions(groups, profiles):
    """Drop one coordinate of every activated block, independently."""
    for omitted in product(*groups):
        skip = set(omitted)
        selected = tuple(profiles[j] for g in groups for j in g if j not in skip)
        if not independent(selected):
            return False
    return True


def _patterns(options, profiles, surplus):
    """Enumerate disjoint groups of indices. Choices here are profile IDs."""
    keys = sorted(options)
    todo = [(0, frozenset(), surplus, ())]
    while todo:
        i, used, rest, groups = todo.pop()
        if not rest:
            yield groups
            continue
        for j in range(i, len(keys)):
            key = keys[j]
            if len(key)-1 > rest or not used.isdisjoint(key):
                continue
            extended = groups+(key,)
            if _all_omissions(extended, profiles):
                todo.append((j+1, used.union(key), rest-len(key)+1, extended))


def _different_blocks(groups, options, prices):
    """Distinct hash colors make the choices of real block IDs independent."""
    candidates = sorted({i for g in groups for i in options[g]})
    if len(candidates) < len(groups):
        return
    index = {x:i for i, x in enumerate(candidates)}
    for mask in bit_masks(len(candidates), len(groups)):
        by_color = []
        for g in groups:
            values = defaultdict(dict)
            for i, ports in options[g].items():
                values[index[i] & mask].setdefault((len(g)-1)*prices[i], (i, ports))
            by_color.append(values)
        for colors in product(*(tuple(values) for values in by_color)):
            if len(set(colors)) != len(groups):
                continue
            # Every partial state extends. Its sumset cannot be larger than
            # the final one because appending any fixed suffix is injective.
            ways = {0: ()}
            for values, color in zip(by_color, colors):
                more = {}
                for a, prefix in ways.items():
                    for b, option in values[color].items():
                        more.setdefault(a+b, prefix+(option,))
                ways = more
            yield from ways.items()


class OddBlocks:
    """Blocks are disjoint lists of vertices. All other vertices form X."""
    def __init__(self, n, edges, blocks):
        if type(n) is not int or n < 0:
            raise ValueError("invalid graph size")
        self.n = n
        self.edges = tuple(tuple(e) for e in edges)
        self.blocks = tuple(tuple(part) for part in blocks)
        self.owner = {}
        self.internal = []
        self.stats = Counter()
        self._cache = {}
        for i, part in enumerate(self.blocks):
            if len(part) % 2 == 0:
                raise ValueError("blocks must have odd order")
            g = nx.Graph()
            for v in part:
                if type(v) is not int or not 0 <= v < n or v in self.owner:
                    raise ValueError("invalid vertex partition")
                self.owner[v] = i
                g.add_node(v)
            self.internal.append(g)
        self.outside = tuple(v for v in range(n) if v not in self.owner)
        self.surplus = len(self.outside)-len(self.blocks)
        self.port = {v:{} for v in self.owner}
        edges_in = defaultdict(list)
        for i, (u, v, w) in enumerate(self.edges):
            if (not all(type(x) is int for x in (u, v, w)) or u == v
                    or not 0 <= min(u, v) <= max(u, v) < n):
                raise ValueError("expected distinct zero-based endpoints and integer weights")
            if u in self.owner and v in self.owner:
                a = self.owner[u]
                if a != self.owner[v]:
                    raise ValueError("edge across two different odd blocks")
                g = self.internal[a]
                if not g.has_edge(u, v):
                    g.add_edge(u, v, eid=i)
                edges_in[u].append((v, 2*w))
                edges_in[v].append((u, 2*w))
            else:
                if u not in self.owner:
                    u, v = v, u
                if u not in self.owner:
                    raise ValueError("the outside set must be stable")
                self.port[u].setdefault(v, i)
        p = _potentials(self.owner, edges_in)
        other = defaultdict(list)
        for u, v, w in self.edges:
            if u in self.owner and v in self.owner:
                continue
            if u not in self.owner:
                u, v = v, u
            a = n+self.owner[u]
            other[a].append((v, 2*w-p[u]))
            other[v].append((a, 2*w-p[u]))
        q = _potentials(self.outside+tuple(n+i for i in range(len(self.blocks))), other)
        self.prices = tuple(q[n+i] for i in range(len(self.blocks)))
        self.constant = sum(p.values())+sum(q.values())
        for i, part in enumerate(self.blocks):
            for v in part:
                if self._inside(i, (v,)) is None:
                    raise ValueError("a block is not factor-critical")

    def _inside(self, i, exposed):
        key = i, frozenset(exposed)
        if key not in self._cache:
            g = self.internal[i]
            self._cache[key] = _perfect(g.subgraph(set(g)-key[1]))
        return self._cache[key]

    def _portal_assignment(self):
        """One normal column per block and one optional sink per actual port."""
        rank = {v:i for i, v in enumerate(self.outside)}
        mandatory = [sorted({rank[x] for u in g for x in self.port[u]}) for g in self.blocks]
        names = tuple(v for v in sorted(self.owner) if self.port[v])
        optional = [[rank[x] for x in self.port[v]] for v in names]
        net = assignment_network(len(rank), mandatory, optional)
        return net, {len(rank)+i:v for i, v in enumerate(names)}

    def _local_options(self, partition, names):
        """Realize a prescribed set of profiles by attaching one dummy per profile."""
        data = [defaultdict(list) for _ in self.blocks]
        for j, active in enumerate(partition.classes):
            for pos in active:
                u = names[pos]
                data[self.owner[u]][j].append(u)
        options = defaultdict(dict)
        for i, neighbors in enumerate(data):
            upto = min(self.surplus+1, len(neighbors))
            for k in range(3, upto+1, 2):
                for key in combinations(sorted(neighbors), k):
                    if not _all_omissions((key,), partition.profiles):
                        continue
                    g = self.internal[i].copy()
                    for j in key:
                        g.add_node(self.n+j)
                        g.add_edges_from((self.n+j, u) for u in neighbors[j])
                    self.stats["local_tests"] += 1
                    links = nx.max_weight_matching(g, maxcardinality=True)
                    if len(links)*2 == len(g):
                        mate = {p:q for a,b in links for p,q in ((a,b),(b,a))}
                        options[key][i] = tuple(mate[self.n+j] for j in key)
        return options

    def _expand(self, chosen):
        """Return allowed replacements at each position of an active block."""
        alternatives = []
        for i, taken in chosen:
            sites = [set([u]) for u in taken]
            for v in self.blocks[i]:
                if v in taken or not self.port[v]:
                    continue
                for j, u in enumerate(taken):
                    if self._inside(i, (set(taken)-{u}) | {v}) is not None:
                        # A single valid site per alternative suffices.
                        sites[j].add(v)
                        break
                else:
                    raise ArithmeticError("the alternating-path exchange failed")
            alternatives.append(sites)
        return alternatives

    def _lift(self, chosen):
        """One expanded position per group. All other positions keep their port."""
        active = dict(chosen)
        self.stats["coupled"] += int(len(active) > 1)
        options = self._expand(chosen)
        for expand in product(*(range(len(ports)) for _, ports in chosen)):
            self.stats["lift_attempts"] += 1
            slots, owner = [], []
            for i, block in enumerate(self.blocks):
                if i not in active:
                    slots.append(block)
                    owner.append(i)
            for (i, ports), sites, picked in zip(chosen, options, expand):
                for j, v in enumerate(ports):
                    slots.append(sorted(sites[j]) if j == picked else (v,))
                    owner.append(i)
            if len(slots) != len(self.outside):
                raise ArithmeticError("wrong number of external slots")
            incidence = {}
            for pos, candidates in enumerate(slots):
                incidence[pos] = {x:v for v in candidates for x in self.port[v]}
            hits, _ = matching(range(len(slots)), incidence)
            if len(hits) != len(slots):
                continue
            exposed = [[] for _ in self.blocks]
            witness = []
            for j, x in hits.items():
                v = incidence[j][x]
                if owner[j] in active and v not in active[owner[j]]:
                    self.stats["changed_port"] += 1
                exposed[owner[j]].append(v)
                witness.append(self.port[v][x])
            for i, ports in enumerate(exposed):
                if len(set(ports)) != len(ports):
                    raise ArithmeticError("repeated port")
                fill = self._inside(i, ports)
                if fill is None:
                    raise ArithmeticError("missing completion")
                witness.extend(fill)
            return tuple(sorted(witness))
        raise ArithmeticError("the all-omissions condition did not lift")

    def spectrum(self):
        d = self.surplus
        if d < 0 or d % 2 or self.n % 2:
            return {}
        net, names = self._portal_assignment()
        if net is None:
            return {}
        if d == 0:
            return {self.constant//2: self._lift(())}
        active = [j for j, v in names.items() if len(self.blocks[self.owner[v]]) > 1]
        if len(active) < d+1:
            return {}
        cover = CutCover(net, active, d)
        answer = {}
        for parts in cover.partitions(d+d//2):
            self.stats["partitions"] += 1
            options = self._local_options(parts, names)
            for groups in _patterns(options, parts.profiles, d):
                self.stats["patterns"] += 1
                for extra, chosen in _different_blocks(groups, options, self.prices):
                    value, remainder = divmod(self.constant + extra, 2)
                    if remainder:
                        raise ArithmeticError("fractional outcome")
                    if value in answer:
                        continue
                    witness = self._lift(chosen)
                    if (sorted(x for j in witness for x in self.edges[j][:2]) != list(range(self.n))
                            or sum(self.edges[j][2] for j in witness) != value):
                        raise ArithmeticError("invalid witness")
                    answer[value] = witness
        return answer
