"""Look for a single price vector ruling out all exact-weight local choices.

The cost table is exact. The price loop is bounded. It can also return a
convex combination of local choices meeting all balances on average.
"""

from dataclasses import dataclass
from collections import Counter, defaultdict


@dataclass(frozen=True)
class Result:
    status: str
    rounds: int
    prices: tuple = ()
    value: int | None = None
    choices: tuple = ()
    mixture: tuple = ()


class Paths:
    """Pick one entry from each menu with an exact sum of primary costs.

    Each entry is a triple (cost, coordinate, sign). Its contribution to
    the balance sum is a signed unit vector. A solution pays the demand.
    """

    def __init__(self, menus, target, demand):
        self.profile = None
        self.menus = tuple(tuple(row) for row in menus)
        self.target = target
        self.demand = tuple(demand)
        groups = []
        for row in self.menus:
            m = defaultdict(list)
            for j, (cost, coord, sign) in enumerate(row):
                m[cost].append((coord, sign, j))
            groups.append(dict(m))
        self.groups = groups

    def best(self, p):
        """Return one path of minimum discrepancy price, or None."""
        state = {0: -sum(x * y for x, y in zip(self.demand, p, strict=True))}
        history = []
        for row in self.groups:
            options = []
            for cost, entries in row.items():
                val, j = min((s * p[i], j) for i, s, j in entries)
                options.append((cost, val, j))
            nxt = {}
            back = {}
            for start, fee in state.items():
                for cost, val, j in options:
                    total = start + cost
                    if total not in nxt or fee + val < nxt[total]:
                        nxt[total] = fee + val
                        back[total] = (start, j)
            history.append(back)
            state = nxt
        if self.target not in state:
            return None
        selected = []
        k = self.target
        for back in reversed(history):
            k, j = back[k]
            selected.append(j)
        return state[self.target], tuple(reversed(selected))

    def defect(self, chosen):
        d = [-x for x in self.demand]
        primary = 0
        for row, j in zip(self.menus, chosen, strict=True):
            t, i, s = row[j]
            d[i] += s
            primary += t
        if primary != self.target:
            raise ValueError("wrong primary cost")
        return tuple(d)

    def probe(self, steps, initial=None):
        """All operations use integers. A repeated price gives a mixture."""
        p = tuple(initial) if initial is not None else (0,) * len(self.demand)
        seen = {}
        paths = []
        for j in range(steps):
            if p in seen:
                return Result("mixture", j, mixture=tuple(paths[seen[p] :]))
            seen[p] = j
            hit = self.best(p)
            if hit is None:
                return Result("empty", j + 1)
            val, path = hit
            if val > 0:
                return Result("cut", j + 1, prices=p, value=val)
            delta = self.defect(path)
            if not any(delta):
                return Result("hit", j + 1, choices=path)
            if self.profile is not None and j > 0:
                fixed, _ = self.profile(path)
                if fixed is not None:
                    return Result("hit", j + 1, choices=fixed)
            paths.append(path)
            p = tuple(a + b for a, b in zip(p, delta))
        return Result("unknown", steps)

    def check(self, z):
        if z.status == "cut":
            assert self.best(z.prices)[0] == z.value > 0
        elif z.status == "empty":
            assert self.best((0,) * len(self.demand)) is None
        elif z.status == "hit":
            assert not any(self.defect(z.choices))
        elif z.status == "mixture":
            assert z.mixture
            ds = [self.defect(v) for v in z.mixture]
            assert not any(map(sum, zip(*ds, strict=True)))
        else:
            assert z.status == "unknown"


def incidence(vertices, edges, pairs, target):
    """Price opposite uses of each edge, with zero net demand."""
    coords = {u: [] for u in vertices}
    for j, ((u, v), (a, b)) in enumerate(zip(edges, pairs, strict=True)):
        coords[u].append((a, j, 1))
        coords[v].append((b, j, -1))
    prob = Paths([coords[v] for v in vertices], target, [0] * len(edges))

    def recover(choice):
        used = Counter(row[j][1] for row, j in zip(prob.menus, choice, strict=True))
        if any(k != 2 for k in used.values()):
            raise ArithmeticError("endpoint disagreement")
        return tuple(sorted(used))

    return prob, recover


def assignment(rows, cols, edges, values, target):
    """Group columns with identical options. Charge every cost to a row."""
    adj = {v: {} for v in cols}
    for i, ((u, v), w) in enumerate(zip(edges, values, strict=True)):
        if u not in rows:
            u, v = v, u
        adj[v][u, w] = i
    types = defaultdict(list)
    for v in sorted(cols):
        types[tuple(sorted(adj[v]))].append(v)
    C = list(types.values())
    by = {u: [] for u in rows}
    for j, signature in enumerate(types):
        for u, a in signature:
            by[u].append((a, j, 1))
    vertices = sorted(rows)
    demand = [len(v) for v in C]
    prob = Paths([by[u] for u in vertices], target, demand)

    def recover(choice):
        pools = [list(T) for T in C]
        selected = []
        for u, idx in zip(vertices, choice, strict=True):
            a, j, _ = by[u][idx]
            v = pools[j].pop()
            selected.append(adj[v][u, a])
        return tuple(sorted(selected))

    def price_for_profile(choice):
        # If the currently selected row costs can be paid using distinct
        # columns, recover a matching. Otherwise price the columns in an
        # explicit Hall obstruction for these costs.
        from span_flow import matching

        allowed = {}
        for u, j in zip(vertices, choice, strict=True):
            a = by[u][j][0]
            row = {
                col: tag for tag, (cost, i, _) in enumerate(by[u]) if a == cost for col in C[i]
            }
            allowed[u] = row
        left, right = matching(vertices, allowed)
        if len(left) == len(vertices):
            return tuple(allowed[u][left[u]] for u in vertices), None
        frontier = [u for u in vertices if u not in left]
        found = set(frontier)
        touched = set()
        for u in frontier:
            for v in allowed[u]:
                touched.add(v)
                if v not in right:
                    raise ArithmeticError("augmenting path remains")
                x = right[v]
                if x not in found:
                    found.add(x)
                    frontier.append(x)
        if len(touched) >= len(found):
            raise ArithmeticError("missing deficiency")
        return None, tuple(int(cl[0] in touched) for cl in C)

    prob.profile = price_for_profile

    return prob, recover


def separate(prob, steps):
    """Try restoring a local profile and test its Hall obstruction.

    A Hall obstruction refers only to one profile. It proves a global
    negative answer only after another optimization across all profiles.
    """
    if steps <= 0:
        return Result("unknown", 0)
    if prob.profile is not None:
        trial = prob.best([0] * len(prob.demand))
        if trial is None:
            return Result("empty", 1)
        witness, prices = prob.profile(trial[1])
        if witness is not None:
            return Result("hit", 1, choices=witness)
        optimum, choice = prob.best(prices)
        if optimum > 0:
            return Result("cut", 2, prices=prices, value=optimum)
        witness, _ = prob.profile(choice)
        if witness is not None:
            return Result("hit", 2, choices=witness)
    return prob.probe(steps)


def filter_choices(V, E, t, pot, parts, steps, stats):
    """Apply both models. Return edge indices on the unexpanded graph."""
    edges = tuple((e.u, e.v) for e in E)
    original = tuple(e.value for e in E)
    p, adjusted = pot
    targets = [(t, original), (2 * t - sum(p.values()), adjusted)]
    instances = []
    if parts:
        for value, weights in targets:
            for rows, cols in (parts, parts[::-1]):
                instances.append(assignment(rows, cols, edges, weights, value))
    else:
        for value, weights in targets:
            instances.append(incidence(sorted(V), edges, [(a, 0) for a in weights], value))
            instances.append(incidence(sorted(V), edges, [(0, a) for a in weights], value))
    for prob, lift in instances:
        z = separate(prob, steps)
        stats["balance_tests"] += 1
        stats["balance_rounds"] += z.rounds
        if z.status == "unknown":
            continue
        prob.check(z)
        if z.status in ("empty", "cut"):
            stats["balance_" + z.status] += 1
            return "reject", None
        if z.status == "hit":
            ids = lift(z.choices)
            if sum(E[j].value for j in ids) != t or sorted(
                v for j in ids for v in edges[j]
            ) != sorted(V):
                raise ArithmeticError("invalid local agreement")
            stats["balance_hit"] += 1
            return "accept", ids
        stats["balance_mixture"] += 1
    return "unknown", None
