"""Exact Matching by retaining restrictions on the selected red edges.

The default mode is complete but its resource bounds can be exponential.
The bounded mode can return unknown. A negative answer includes a list of
vertex sets that can be checked without calling the matching algorithm.
"""

from collections import Counter
from dataclasses import dataclass


def components(adj, vertices):
    unseen = set(vertices)
    for root in sorted(unseen):
        if root not in unseen:
            continue
        unseen.remove(root)
        todo = [root]
        for u in todo:
            new = unseen & adj[u]
            unseen.difference_update(new)
            todo.extend(sorted(new))
        yield frozenset(todo)


def bipartition(adj, vertices):
    sides = {}
    for s in sorted(vertices):
        if s in sides:
            continue
        sides[s] = 0
        todo = [s]
        for v in todo:
            for x in sorted(adj[v] & vertices):
                if x not in sides:
                    sides[x] = 1 - sides[v]
                    todo.append(x)
                elif sides[x] == sides[v]:
                    return None
    A = {x for x in sides if sides[x] == 0}
    return frozenset(A), vertices - A


@dataclass(frozen=True)
class Rule:
    # Item i pays c when selected for c>0, or -c when omitted for c<0.
    # The final bit mask charges one per component of odd residual order.
    pairs: tuple
    budget: int
    toggle: tuple = ()
    base: int = 0

    def rejects(self, bits):
        mask = self.base
        for i, diff in self.toggle:
            if bits >> i & 1:
                mask ^= diff
        odd = mask.bit_count()
        return (
            odd + sum(abs(c) for i, c in self.pairs if bool(bits >> i & 1) == (c > 0))
            > self.budget
        )

    def support(self):
        return sorted(set(i for i, _ in self.pairs).union(i for i, _ in self.toggle))


class Model:
    def __init__(self, instance):
        if not isinstance(instance, dict) or set(instance) != {"n", "r", "edges"}:
            raise ValueError("expected n, r, edges")
        n = instance["n"]
        if type(n) is not int or n < 0 or type(instance["r"]) is not int:
            raise ValueError("an integer target and nonnegative order are required")
        self.target = instance["r"]
        self.edges = tuple(tuple(e) for e in instance["edges"])
        if n > 2 * len(self.edges):
            raise ValueError("too few endpoints for this model")
        self.V = frozenset(range(n))
        self.adj = {u: set() for u in self.V}
        self.blue = {}
        self.red = {v: [] for v in self.V}
        active = []
        for i, e in enumerate(self.edges):
            if len(e) != 3 or any(type(x) is not int for x in e):
                raise ValueError("expected integer triples")
            u, v, c = e
            if min(u, v) < 0 or max(u, v) >= n or u == v or c < 0:
                raise ValueError("invalid endpoint or negative price")
            if c:
                active.append(i)
                self.red[u].append(i)
                self.red[v].append(i)
            else:
                self.adj[u].add(v)
                self.adj[v].add(u)
                self.blue[u, v] = self.blue[v, u] = i
        # In a two-vertex blue component the two vertices both use red or
        # both use blue. If each has a unique red option, identify the bits.
        same = {i: set() for i in active}
        for u in self.V:
            if len(self.adj[u]) != 1 or len(self.red[u]) != 1:
                continue
            v = next(iter(self.adj[u]))
            if self.adj[v] == {u} and len(self.red[v]) == 1:
                a, b = self.red[u][0], self.red[v][0]
                same[a].add(b)
                same[b].add(a)
        self.groups = tuple(tuple(sorted(A)) for A in components(same, active))
        self.slot = {i: j for j, g in enumerate(self.groups) for i in g}
        self.weights = tuple(sum(self.edges[i][2] for i in g) for g in self.groups)

        # One bit for each blue endpoint pair. Parallel copies have identical
        # coverage conditions. The variable groups remain fixed after pruning.
        self.locations = tuple(
            (u, v) for u in sorted(self.V) for v in sorted(self.adj[u]) if u < v
        )
        touched = [0] * n
        for j, (a, b) in enumerate(self.locations):
            touched[a] |= 1 << j
            touched[b] |= 1 << j
        remove = []
        for group in self.groups:
            mask = 0
            for j in group:
                u, v, _ = self.edges[j]
                mask |= touched[u] | touched[v]
            remove.append(mask)
        self.masks = tuple(remove)
        self.active = (1 << len(self.locations)) - 1

    def prune(self, keep):
        removed = self.active & ~keep
        self.active &= keep
        size = removed.bit_count()
        while removed:
            low = removed & -removed
            removed -= low
            u, v = self.locations[low.bit_length() - 1]
            self.adj[u].remove(v)
            self.adj[v].remove(u)
        return size

    def outside(self, U):
        return set().union(*(self.adj[u] for u in U)) - U

    def rule(self, cut):
        kind, vertices = cut
        if not vertices or any(type(u) is not int or u not in self.V for u in vertices):
            raise ValueError("invalid cut vertices")
        U = frozenset(vertices)
        if kind == "star" and len(U) == 1:
            signs = {next(iter(U)): 1}
            bound = 1
        elif kind == "boundary":
            W = self.outside(U)
            signs = dict.fromkeys(W, 1)
            bound = len(W)
        elif kind == "odd":
            W = self.outside(U)
            odd = sum(len(C) % 2 for C in components(self.adj, U))
            signs = dict.fromkeys(U, -1)
            signs.update(dict.fromkeys(W, 1))
            bound = len(W) - odd
        else:
            raise ValueError("unknown restriction")
        counts = Counter()
        for u, s in signs.items():
            for i in self.red[u]:
                counts[self.slot[i]] += s
        keep = tuple(sorted((j, c) for j, c in counts.items() if c))
        if kind == "boundary":
            mask = 0
            toggle = Counter()
            pos = 0
            for C in components(self.adj, U):
                touching = Counter(self.slot[i] for v in C for i in self.red[v])
                flips = [i for i, c in touching.items() if c % 2]
                if not flips:
                    bound -= len(C) % 2
                    continue
                if len(C) % 2:
                    mask |= 1 << pos
                for i in flips:
                    toggle[i] |= 1 << pos
                pos += 1
            return Rule(keep, bound, tuple(sorted(toggle.items())), mask)
        return Rule(keep, bound - sum(min(0, c) for j, c in keep))

    def selected(self, bits):
        return [e for i, G in enumerate(self.groups) if bits >> i & 1 for e in G]


def order_variables(n, rules):
    # Keep disconnected families of restrictions contiguous.
    links = {j: set() for j in range(n)}
    for rule in rules:
        support = rule.support()
        if not support:
            continue
        root = support[0]
        for j in support:
            links[root].add(j)
            links[j].add(root)
    return [x for part in components(links, range(n)) for x in sorted(part)]


def candidate(model, rules, stats, limit=None, sweep=True):
    """Find an exact-cost selection obeying all restrictions in the table.

    -1 denotes an exceeded state budget, None denotes infeasibility.
    """
    weights, target = model.weights, model.target
    if target < 0 or target > sum(weights) or any(r.budget < 0 for r in rules):
        return None
    order = order_variables(len(weights), rules)
    actions = [[] for _ in weights]
    remaining = []
    uses = []
    init = []
    for k, rule in enumerate(rules):
        f = dict(rule.pairs)
        tog = dict(rule.toggle)
        variables = rule.support()
        uses.append(len(variables))
        cap = sum(abs(c) for c in f.values()) + max(
            (x.bit_length() for x in tog.values()), default=0
        )
        remaining.append(cap)
        init.append((min(rule.budget, cap), rule.base))
        for i in variables:
            c = f.get(i, 0)
            actions[i].append((k, max(0, -c), max(0, c), tog.get(i, 0)))
    states = {(0, tuple(init)): (0, model.active if sweep else 0)}
    suffix = sum(weights)
    for i in order:
        suffix -= weights[i]
        nxt = {}
        for k, a, b, _ in actions[i]:
            remaining[k] -= a + b
            uses[k] -= 1
        for (value, slack), (bits, alive) in states.items():
            for select in (0, 1):
                amount = value + select * weights[i]
                if not amount <= target <= amount + suffix:
                    continue
                capacities = list(slack)
                for k, a, b, flip in actions[i]:
                    rem, par = slack[k]
                    rem -= b if select else a
                    par ^= flip * select
                    if rem < 0 or (not uses[k] and rem < par.bit_count()):
                        break
                    capacities[k] = (min(rem, remaining[k]), par) if uses[k] else (0, 0)
                else:
                    key = (amount, tuple(capacities))
                    mask = alive & ~model.masks[i] if select and alive else alive
                    if key in nxt:
                        saved, m = nxt[key]
                        nxt[key] = saved, m | mask
                    else:
                        nxt[key] = bits | (select << i), mask
                    if limit is not None and len(nxt) > limit:
                        return -1
        states = nxt
        stats["width"] = max(stats.get("width", 0), len(states))
        if not states:
            return None
    return next(iter(states.values()))


def max_matching(adj, U):
    """A symmetric mate map on the covered vertices."""
    sides = bipartition(adj, U)
    if sides is not None:
        from span_flow import matching

        rows, cols = sides
        L, R = matching(sorted(rows), {u: sorted(adj[u] & cols) for u in rows})
        return L | R
    import networkx as nx

    graph = nx.Graph()
    graph.add_nodes_from(sorted(U))
    graph.add_edges_from((u, v) for u in sorted(U) for v in sorted(adj[u] & U) if u < v)
    mate = {}
    for u, v in nx.max_weight_matching(graph, maxcardinality=True):
        mate[u] = v
        mate[v] = u
    return mate


def obstructions(model, R, mate, parity):
    """Separate a failed completion by blue neighborhoods or a Tutte set."""
    adj = model.adj
    sides = bipartition(adj, model.V)
    if sides is not None:
        for A in sides:
            for u in sorted((R & A) - mate.keys()):
                reached = {u}
                todo = [u]
                for v in todo:
                    for j in sorted(adj[v] & R):
                        if j not in mate:
                            raise ArithmeticError("unmatched neighbor")
                        w = mate[j]
                        if w not in reached:
                            reached.add(w)
                            todo.append(w)
                N = model.outside(reached)
                # Add all rows with the same or a smaller neighborhood.
                closed = tuple(x for x in sorted(A) if adj[x] <= N)
                yield "odd", closed
        return
    # If the residual graph has no odd component, find a Gallai--Edmonds
    # barrier by determining which vertices can be left exposed.
    barrier = set()
    parts = [C for C in components(adj, R) if len(C) % 2]
    if not parts:
        D = {v for v in R if v not in mate or len(max_matching(adj, R - {v})) == len(mate)}
        barrier = model.outside(D) & R
        parts = [C for C in components(adj, R - barrier) if len(C) % 2]
    if len(parts) <= len(barrier):
        raise ArithmeticError("no Tutte obstruction found")
    owners = {u: j for j, C in enumerate(parts) for u in C}
    if not parity:
        yield "odd", tuple(sorted(owners))
        return
    # Enlarge each piece by covered vertices. Keep the pieces separate
    # and keep all their uncovered outside neighbors inside the barrier.
    excluded = R - barrier - owners.keys()
    for u in sorted(model.V - R):
        if adj[u] & excluded:
            continue
        touching = {owners[v] for v in adj[u] if v in owners}
        if len(touching) == 1:
            owners[u] = touching.pop()
    yield "boundary", tuple(sorted(owners))


def solve(instance, *, bounded=False, rounds=None, width=None, parity=True, sweep=True):
    """A complete finite algorithm unless limited. No polynomial bound in full mode."""
    stats = {"width": 0, "trials": 0}
    cuts = []
    rules = []
    used = set()

    def answer(z, w=None):
        return {"verdict": z, "witness": w, "cuts": cuts, "stats": stats}

    n = instance["n"]
    if n > 2 * len(instance["edges"]):
        return answer("no")
    model = Model(instance)
    if n % 2:
        return answer("no")
    m = len(model.groups)
    stats["variables"] = m
    if bounded:
        rounds = (m + 1) ** 2 if rounds is None else rounds
        width = (n + 1) ** 2 if width is None else width

    def remember(cut, require=None):
        r = model.rule(cut)
        if r in used:
            return
        if require is not None and not r.rejects(require):
            raise ArithmeticError("restriction does not separate")
        used.add(r)
        rules.append(r)
        cuts.append([cut[0], list(cut[1])])

    if sweep:
        # Enforce disjoint sets of star constraints before the first query.
        reserved = set()
        for u in sorted(model.V, key=lambda x: (-len(model.red[x]), x)):
            scope = {model.slot[j] for j in model.red[u]}
            if len(model.red[u]) > 1 and reserved.isdisjoint(scope):
                remember(("star", (u,)))
                reserved.update(scope)
    while True:
        if sweep:
            for u in sorted(model.V):
                if not model.adj[u]:
                    remember(("odd", (u,)))
        result = candidate(model, rules, stats, width, sweep)
        if result is None:
            return answer("no")
        if result == -1:
            return answer("unknown")
        bits, keep = result
        if sweep:
            gone = model.prune(keep)
            if gone:
                cuts.append(["sweep", []])
                stats["blue_pruned"] = stats.get("blue_pruned", 0) + gone
                continue
        if rounds is not None and stats["trials"] >= rounds:
            return answer("unknown")
        stats["trials"] += 1
        ids = model.selected(bits)
        counts = Counter(v for i in ids for v in model.edges[i][:2])
        add = [("star", (v,)) for v in sorted(counts) if counts[v] > 1]
        if not add:
            R = model.V - counts.keys()
            mate = max_matching(model.adj, R)
            if len(mate) == len(R):
                ids += [model.blue[u, v] for u, v in mate.items() if u < v]
                return answer("yes", sorted(ids))
            add = list(obstructions(model, R, mate, parity))
        before = len(cuts)
        for cut in add:
            remember(cut, bits)
        if len(cuts) == before:
            raise ArithmeticError("no progress")


def verify(instance, answer, width=None):
    """Validate a positive or negative answer. No call to a matching oracle.

    The negative checker rebuilds valid inequalities and reruns the table.
    It deliberately ignores any solver statistics supplied by the proof.
    """
    try:
        n = instance["n"]
        E = instance["edges"]
        if answer["verdict"] == "yes":
            ids = answer["witness"]
            return (
                len(ids) * 2 == n
                and all(type(i) is int and 0 <= i < len(E) for i in ids)
                and sorted(v for i in ids for v in E[i][:2]) == list(range(n))
                and sum(E[i][2] for i in ids) == instance["r"]
            )
        if answer["verdict"] != "no":
            return False
        if n % 2 or n > 2 * len(E):
            return True
        model = Model(instance)
        rules = []
        for cut in answer["cuts"]:
            if cut == ["sweep", []]:
                hit = candidate(model, rules, {}, width)
                if hit == -1:
                    return False
                if hit is None:
                    return True
                model.prune(hit[1])
            else:
                rules.append(model.rule(cut))
        return candidate(model, rules, {}, width, False) is None
    except (KeyError, TypeError, ValueError, IndexError):
        return False


def main():
    from pathlib import Path
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--bounded", action="store_true")
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    q = json.loads(args.input.read_text())
    if args.verify:
        if not verify(q, json.loads(args.verify.read_text())):
            raise SystemExit("verification failed")
        print("verified")
        return
    print(json.dumps(solve(q, bounded=args.bounded)))


if __name__ == "__main__":
    main()
