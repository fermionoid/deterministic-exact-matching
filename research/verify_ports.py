"""Local lemmas for bvn3.md. Research draft, awaiting independent review.

Integer arithmetic, standard library. Run this module from research/.
A port consists of a cell (wire, position) and a bit (0 head, 1 tail).
The position is an order key within the wire. Insert exactly the marked
cells. The graph contains all base wires and just the specified links.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

from solid import adjacency, fractional_obstruction


def require(claim, *data):
    if not claim:
        raise AssertionError(data)


def label(row, col):
    return int((col-row) % 3 == 1)


def head(wire, pos=0):
    return wire, pos, 0


def tail(wire, pos=0):
    return wire, pos, 1


def wire_ends(w, triangle):
    if w >= 9:
        require(triangle and w < 12, w)
        return (w+1) % 3, (w+2) % 3, 0
    i, j = divmod(w, 3)
    if triangle:
        return (j if i == 0 else 2+i), 5+j, label(i, j)
    return i, 3+j, label(i, j)


class Case:
    """Known weights times a constant, plus one independent label per link."""

    def __init__(self, triangle, links):
        used = [port for pair in links for port in pair]
        require(len(set(used)) == len(used), links)
        cells = sorted({(w, p) for w, p, _ in used})
        base = 8 if triangle else 6
        self.n = base + 2*len(cells)
        self.cell = {c: base+2*i for i, c in enumerate(cells)}
        self.old, self.added = [], []
        self.links = links
        for w in range(12 if triangle else 9):
            u, v, cost = wire_ends(w, triangle)
            for slot in cells:
                if slot[0] == w:
                    a = self.cell[slot]
                    self.old.extend([(u, a, 0), (a, a+1, 0)])
                    u = a+1
            self.old.append((u, v, cost))
        for pair in links:
            x, y = (self.cell[(w, p)]+b for w, p, b in pair)
            require(x != y, links)
            self.added.append((x, y))

    def edges(self, weights):
        require(len(weights) == len(self.added), weights)
        return self.old + [(x, y, w) for (x, y), w in zip(self.added, weights)]

    def constraints(self):
        """Return all (link mask, known remainder) for perfect matchings."""
        adj = [[] for _ in range(self.n)]
        for u, v, c in self.old:
            adj[u].append((v, 0, c))
            adj[v].append((u, 0, c))
        for k, (u, v) in enumerate(self.added):
            adj[u].append((v, 1 << k, 0))
            adj[v].append((u, 1 << k, 0))

        @lru_cache(None)
        def visit(s):
            if s == 0:
                return {(0, 0)}
            u = (s & -s).bit_length()-1
            rest = s ^ (1 << u)
            return {(a | b, (c+d) % 3) for v, a, c in adj[u] if rest >> v & 1
                    for b, d in visit(rest ^ (1 << v))}

        return visit((1 << self.n)-1)

    def assignments(self):
        """Every assignment avoiding 2. Do not impose a gain on a cycle."""
        test = self.constraints()
        return {z for z in product(range(3), repeat=len(self.added))
                if all((c + sum(w for i, w in enumerate(z) if m >> i & 1)) % 3 != 2
                       for m, c in test)}

    def obstruction(self, short=()):
        """Pairs and disjoint odd cycles covering all vertices.

        At each cell specified in short, omit at least one external edge.
        Each such cell must be the only cell on its wire.
        """
        edges = {tuple(sorted(e)) for e in [(i, j) for i, j, _ in self.old]+self.added}
        avoid = []
        for w in short:
            (a,) = [v for (u, _), v in self.cell.items() if u == w]
            boundary = [e for e in edges if (a in e) != (a+1 in e)]
            require(len(boundary) == 4, w, boundary)
            avoid.append(sorted(boundary))
        for dropped in product(*avoid):
            support = edges.difference(dropped)
            rows = fractional_obstruction(adjacency(self.n, support))
            if rows is None:
                continue
            # Check the actual returned witness, independent of how it was found.
            require(sorted(v for r in rows for v in r) == list(range(self.n)), rows)
            require(sum(len(r) % 2 for r in rows) >= 2, rows)
            for row in rows:
                require(len(row) == 2 or len(row) >= 3 and len(row) % 2, row)
                for a, b in zip(row, row[1:]+row[:1]):
                    require(tuple(sorted((a, b))) in support, row)
            return rows
        return None


def orderings(wires, ends):
    """All relative orders, with head/tail coincidences. No port is reused."""
    require(len(wires) == len(ends))
    if not wires:
        yield ()
        return
    w, b = wires[-1], ends[-1]
    for previous in orderings(wires[:-1], ends[:-1]):
        size = len({p for u, p, _ in previous if u == w})
        for rank in range(size+1):
            new = tuple((u, p + int(u == w and p >= rank), side)
                        for u, p, side in previous)
            yield new + ((w, rank, b),)
        for rank in range(size):
            if (w, rank, b) not in previous:
                yield previous + ((w, rank, b),)


def restricted_growth(seq):
    seen = []
    for x in seq:
        if x not in seen:
            if x != len(seen):
                return False
            seen.append(x)
    return True


def check_pair():
    """Two tails and two heads, modulo independent row and column names."""
    count = Counter()
    choices = [t for t in product(range(3), repeat=4) if restricted_growth(t)]
    for rows, cols in product(choices, repeat=2):
        wires = tuple(3*i+j for i, j in zip(rows, cols))
        for ports in orderings(wires, (1, 1, 0, 0)):
            left, right = ports[:2], ports[2:]
            case = Case(False, (left, right))
            if case.obstruction():
                count["odd"] += 1
                continue
            count["survive"] += 1
            require(rows[0] == rows[1] or cols[2] == cols[3], ports)
            # When only the column alternative holds the claim is applied
            # after transposing. The row calculation covers every orientation.
            if rows[0] != rows[1]:
                continue
            r = rows[0]
            overlap = [(a, b) for a in left for b in right
                       if a[0] == b[0] and a[1] >= b[1]]
            require(overlap, ports)
            other = [b for b in right if b[0]//3 != r]
            require(len(other) <= 1, ports)
            cost = 0
            if other:
                require(len(overlap) == 1, ports, overlap)
                s, t = divmod(other[0][0], 3)
                cost = label(r, t)-label(s, t)
            require(case.assignments() == {(a, (cost-a) % 3) for a in range(3)},
                    ports, cost, case.assignments())
    return count


def reject(case, short=()):
    if not case.assignments():
        return "labels"
    require(case.obstruction(short), case.links, short, case.assignments())
    return "odd"


def check_column():
    """Normalize r=0, s=1, i=0. Replace the whole wire (1,t) by one cell."""
    count = Counter()
    for t, free, j, h in product(range(3), repeat=4):
        if j == t:
            continue
        # On wire 00, the standard head is at zero. A free tail on this
        # same wire must precede it. A blocked tail may coincide with it.
        for blocked in (0, 1):
            base = (tail(0, blocked), tail(free, -1), head(0), head(3+t))
            target = 3*h+j
            marks = sorted({p for w, p, b in base if w == target})
            # Insert the new head at an old rank, or in one of the gaps.
            for k in range(2*len(marks)+1):
                pos = k//2
                move = int(k % 2 == 0)

                def rename(port):
                    w, p, bit = port
                    if w != target:
                        return port
                    rank = marks.index(p)
                    return w, rank + move*int(rank >= pos), bit

                a, b, c, d = map(rename, base)
                y = head(target, pos)
                if y in (c, d):
                    continue
                g = Case(False, ((a, b), (c, d), (tail(3+t), y)))
                count[reject(g, (3+t,))] += 1
    return count


def check_triangle_singles():
    count = Counter()
    # Two distinct cells suffice. Try both orders if on the same wire.
    for w, v in combinations(range(12), 2):
        for p, q in product(range(2), repeat=2):
            count[one_link((w, 0, p), (v, 0, q))] += 1
    for w in range(12):
        for p, q in product(range(2), repeat=2):
            count[one_link((w, 0, p), (w, 1, q))] += 1
    return count


def one_link(a, b):
    graph = Case(True, ((a, b),))
    if graph.obstruction():
        return "odd"
    # The same-wire forward arc can be parallel to a base edge.
    # Parallel copies are kept distinct by the label test.
    values = {x for x, in graph.assignments()}
    x, y = a[0], b[0]
    if x >= 9 or y >= 9:
        if x >= 9 and y >= 9:
            require(values == {0}, a, b, values)
        else:
            w, _, side = a if x < 9 else b
            i, j = divmod(w, 3)
            require(not side or i == 0, a, b)
            require(values == {(label(0, j)-label(i, j)) % 3}, a, b, values)
    else:
        require(a[2] or b[2], a, b)
        if a[2] and b[2]:
            if x < 3 and y < 3:
                require(values == {0}, a, b, values)
            else:
                require({x//3, y//3} == {1, 2}, a, b)
        else:
            source, target = (x, y) if a[2] else (y, x)
            i, k = source//3, target//3
            j = target % 3
            require(values == {(label(i, j)-label(k, j)) % 3}, a, b, values)
    return "survive"


def check_triangle_other():
    count = Counter()
    # Endpoint in row 1, column 0. The extra tail lies in row 2.
    for j, k in product(range(3), repeat=2):
        for pos in (-1, 1) if j == k else (0,):
            g = Case(True, ((tail(3), tail(6+j)), (tail(6+k, pos), head(3))))
            count[reject(g, (3,))] += 1
    return count


def terminal_configurations():
    # A source is a triangle-side vertex or an external row-0 tail.
    ports = [(w, b) for w in range(9, 12) for b in range(2)] + [(w, 1) for w in range(3)]
    for j, (a, b), (c, d) in product(range(3), ports, ports):
        for pos in (-1, 0, 1) if a == c else (0,):
            x, y = (a, 0, b), (c, pos, d)
            if x != y:
                yield j, x, y


def terminal_case(j, x, y, double=None):
    # In the doubled alternative the exit to the tail link comes before
    # the entrance. Add the zero backward arc as a fourth single transition.
    wires = (3, 6+j)
    portals = [(tail(3), tail(6+j)), (x, head(3, int(double == 3))),
               (y, head(6+j, int(double == 6+j)))]
    obj = Case(True, tuple(portals))
    if double is not None:
        require(double in wires)
        obj.old.append((obj.cell[(double, 1)]+1, obj.cell[(double, 0)], 0))
    return obj


def check_triangle_terminals():
    count = Counter()
    for j, x, y in terminal_configurations():
        g = terminal_case(j, x, y)
        if not g.assignments():
            count["labels"] += 1
        elif g.obstruction((3, 6+j)):
            count["odd"] += 1
        else:
            require(g.obstruction(), j, x, y)
            for wire in (3, 6+j):
                require(not terminal_case(j, x, y, wire).assignments(), j, x, y, wire)
            count["order"] += 1
    return count


def run():
    return {name: dict(task()) for name, task in (
        ("two turns", check_pair), ("column", check_column),
        ("triangle, one link", check_triangle_singles),
        ("triangle, other row", check_triangle_other),
        ("triangle, last entrances", check_triangle_terminals))}


if __name__ == "__main__":
    for task, report in run().items():
        print(task, sum(report.values()), report)
