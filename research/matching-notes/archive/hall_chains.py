"""Exact red/blue matching via closed-set chains and Gram matrices.

See hall_chains.md. No external packages required. Tree leaves are integers,
internal nodes are ordered pairs. A witness is a tuple of original edge IDs.
"""
from collections import defaultdict
from itertools import product
from math import gcd


def bits(mask):
    while mask:
        e = mask & -mask
        yield e
        mask ^= e


def size(mask):
    return bin(mask).count("1")


class Relation:
    """A bipartite relation, using single-bit vertices throughout."""
    def __init__(self, left, right, adj):
        self.left, self.right, self.adj = left, right, adj
        closed = {right}
        for x in bits(left):
            closed |= {s & ~adj[x] for s in closed}
        closed.discard(0)
        # Iterative: append one strictly larger set to each earlier chain.
        chains = [()]
        for s in sorted(closed):
            neighbors = sum(x for x in bits(left) if adj[x] & s)
            chains += [chain+((s, neighbors),) for chain in chains
                       if not chain or not chain[-1][0] & ~s]
        self.chains = chains

    def value(self, a, b):
        if size(a) != size(b):
            return 0
        return sum((-1)**len(c) for c in self.chains
                   if all(size(a & u) < size(b & s) for s, u in c))

    def features(self, a):
        return {(i, size(a), tuple(size(a & u) for s, u in c)): 1
                for i, c in enumerate(self.chains)
                if all(size(a & u) < size(s) for s, u in c)}


class Basis:
    """Integer row elimination. Divide by content after every step."""
    def __init__(self):
        self.rows = {}

    def independent(self, row, insert=False):
        v = dict(row)
        while v:
            i = min(v)
            if i not in self.rows:
                if insert:
                    self.rows[i] = v
                return True
            w = self.rows[i]
            a, b = w[i], v[i]
            v = {j: a*v.get(j, 0)-b*w.get(j, 0) for j in v.keys() | w.keys()}
            g = gcd(*v.values())
            v = {j: x//g for j, x in v.items() if x}
        return False


def gram(parent, mid, keep=0, take=0):
    """Return nonzero columns of (2). Both restrictions are bit masks."""
    assert not keep & take
    a, b = mid.left, mid.right
    # Count the difference left-minus-right at the crossing. Each inequality
    # needs just the difference too. The two parent features record actual
    # retained counts. Do not apply one-sided truncation to differences.
    columns = defaultdict(lambda: defaultdict(int))
    for i, c in enumerate(parent.chains):
        for j in range(i+1):
            d = parent.chains[j]
            cd = c+d
            limits = tuple(size(s) for s, u in cd)
            for chain in mid.chains:
                k = len(chain)
                offset = 2+k
                z = (0,)*(offset+len(cd))
                dp = {z: 1}
                for x in bits(a | b):
                    choices = []
                    if not x & take:
                        choices.append((0,)*(1+k)+(1,)+tuple(
                            int(bool(u & x)) for s, u in cd))
                    if not x & keep:
                        choices.append(((1,) if x & a else (-1,))+tuple(
                            int(bool(u & x))-int(bool(s & x)) for s, u in chain
                        )+(0,)*(1+len(cd)))
                    new = defaultdict(int)
                    for base, count in dp.items():
                        for increment in choices:
                            key = tuple(l+r for l, r in zip(base, increment))
                            if all(v < lim for v, lim in zip(key[offset:], limits)):
                                new[key] += count
                    dp = new
                for key, count in dp.items():
                    if key[0] or any(x >= 0 for x in key[1:1+k]):
                        continue
                    col = i, key[1+k], key[offset:offset+len(c)]
                    row = j, key[1+k], key[offset+len(c):]
                    val = (-1)**k * count
                    columns[col][row] += val
                    if i != j:
                        columns[row][col] += val
    out = {}
    for col, row in columns.items():
        assert all(x >= 0 for x in row.values())
        if any(row.values()):
            out[col] = {j: x for j, x in row.items() if x}
    return out


def match(a, b, adj, ids):
    """An ordinary bipartite matching, or None. Use iterative augmentations."""
    if size(a) != size(b):
        return None
    used = {}
    for x in bits(a):
        queue, prev, seen = [x], {}, 0
        for u in queue:
            for y in bits(adj[u] & b & ~seen):
                seen |= y
                if y not in used:
                    while u != x:
                        used[y] = u
                        u, y = prev[u]
                    used[y] = x
                    break
                v = used[y]
                prev[v] = (u, y)
                queue.append(v)
            else:
                continue
            break
        else:
            return None
    return tuple(ids[x, y] for y, x in used.items())


def representatives(a, b, parent, ids, brute):
    """One color at a join. Produce an actual basis, never a signed answer."""
    adj = parent.adj
    if not a or not b or not any(adj[x] & b for x in bits(a)):
        return [(a | b, (), parent.features(a | b))]
    basis, ans = Basis(), []
    if size(a | b) <= brute:
        s = a | b
        while True:
            witness = match(a & ~s, b & ~s, adj, ids)
            if witness is not None:
                f = parent.features(s)
                if basis.independent(f, True):
                    ans.append((s, witness, f))
            if not s:
                return ans
            s = (s-1) & (a | b)
    mid = Relation(a, b, adj)
    matrix = gram(parent, mid)

    def outside(columns):
        return any(basis.independent(col) for col in columns.values())

    while outside(matrix):
        keep = take = 0
        for x in bits(a | b):
            if outside(gram(parent, mid, keep | x, take)):
                keep |= x
            else:
                take |= x
        f = parent.features(keep)
        witness = match(a & take, b & take, adj, ids)
        if witness is None or not basis.independent(f, True):
            raise ArithmeticError("Gram witness extraction failed")
        ans.append((keep, witness, f))
    return ans


def balanced(lo, hi):
    if hi-lo == 1:
        return lo
    mid = (lo+hi)//2
    return balanced(lo, mid), balanced(mid, hi)


def spectrum(n, edges, tree=None, brute=8):
    """All red counts mapped to witnesses. Set brute=0 to force Gram joins."""
    if n < 0 or brute < 0:
        raise ValueError("negative size")
    if n % 2:
        return {}
    if not n:
        return {0: ()}
    allv = (1 << n)-1
    adj, ids = [{x: 0 for x in bits(allv)} for _ in range(2)], [{}, {}]
    for i, (u, v, c) in enumerate(edges):
        if not (0 <= u < n and 0 <= v < n and c in (0, 1)):
            raise ValueError("invalid endpoint or color")
        if u != v:
            x, y = 1 << u, 1 << v
            adj[c][x] |= y
            adj[c][y] |= x
            ids[c].setdefault((x, y), i)
            ids[c].setdefault((y, x), i)
    if tree is None:
        tree = balanced(0, n)
    # Entries are (number of red endpoints, (blue mask, red mask), witness).
    done, stack = [], [(tree, False)]
    while stack:
        node, after = stack.pop()
        if isinstance(node, int):
            if not 0 <= node < n:
                raise ValueError("invalid leaf")
            x = 1 << node
            done.append((x, [(0, (x, 0), ()), (1, (0, x), ())]))
            continue
        if not after:
            left, right = node
            stack.extend(((node, True), (right, False), (left, False)))
            continue
        v, right = done.pop()
        u, left = done.pop()
        if u & v:
            raise ValueError("repeated leaf")
        area = u | v
        cut = [Relation(area, allv ^ area, a) for a in adj]
        bases, saved, cache = defaultdict(Basis), [], {}
        for (t, a, wa), (s, b, wb) in product(left, right):
            if area == allv:
                # At the root only fully paired states can contribute.
                if bases[t+s].rows:
                    continue
                w0 = match(a[0], b[0], adj[0], ids[0])
                if w0 is None:
                    continue
                w1 = match(a[1], b[1], adj[1], ids[1])
                if w1 is not None:
                    bases[t+s].independent({0: 1}, True)
                    saved.append((t+s, (0, 0), wa+wb+w0+w1))
                continue
            options = []
            for c in (0, 1):
                key = c, a[c], b[c]
                if key not in cache:
                    cache[key] = representatives(a[c], b[c], cut[c], ids[c], brute)
                options.append(cache[key])
            for (x, wx, fx), (y, wy, fy) in product(*options):
                if any(not adj[0][z] & ~area for z in bits(x)):
                    continue
                if any(not adj[1][z] & ~area for z in bits(y)):
                    continue
                vec = {(i, j): 1 for i in fx for j in fy}
                if bases[t+s].independent(vec, True):
                    saved.append((t+s, (x, y), wa+wb+wx+wy))
        done.append((area, saved))
    if len(done) != 1 or done[0][0] != allv:
        raise ValueError("incomplete tree")
    return {t//2: tuple(sorted(w)) for t, masks, w in done[0][1]
            if masks == (0, 0) and t % 2 == 0}
