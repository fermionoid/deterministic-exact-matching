"""Deterministic checks for the three cyclic groups with a shared blue layer.

Run with python3 -B verify_layer_obstruction.py. Vertices on each shore
have the same numbering. A matching maps each left number to a right one.
"""
from fractions import Fraction
from itertools import permutations, product
from random import Random


def check_slopes(lengths, width):
    # On the centred free box an affine floor would have integer increments
    # k_i, with width * sum(k_i) odd by reflection. Its fractional parts
    # have range width * sum(abs(alpha*h_i - k_i)) < 1. Thus each k_i is
    # the nearest integer and the range is linear between these breakpoints.
    assert width >= 3 and width % 2
    cuts = sorted({Fraction(j, 2*h) for h in lengths for j in range(2*h+1)})
    for lo, hi in zip(cuts, cuts[1:]):
        k = [round((lo+hi)*h/2) for h in lengths]
        if sum(k) % 2:
            for x in (lo, hi):
                assert width * sum(abs(x*h-z) for h, z in zip(lengths, k)) >= 1
    return len(cuts)-1


class Layers:
    def __init__(self, s):
        self.s = s
        self.h = (s, s+1, 2*s*s+2*s+1)
        self.m = 2*s-1
        self.n = sum(self.h)*self.m
        self.r = self.n//2
        self.group, self.next, self.anchors = [], [], []
        for i, h in enumerate(self.h):
            start = len(self.group)
            self.anchors.append(start)
            self.group.extend([i]*h)
            self.next.extend(start+(t+1) % h for t in range(h))
        self.layers = [list(range(j*self.m, (j+1)*self.m))
                       for j in range(sum(self.h))]
        zero = [p for j in self.anchors for p in self.layers[j]]
        self.colour = {}
        for j, left in enumerate(self.layers):
            blue = zero if j in self.anchors else left
            for u in left:
                for v in blue:
                    self.colour[u, v] = 0
                for v in self.layers[self.next[j]]:
                    assert (u, v) not in self.colour
                    self.colour[u, v] = 1
        assert len(self.colour) == (2*sum(self.h)+6)*self.m**2

    def check_connectivity(self):
        # Contract the blue diagonal. Test strong connectivity after each
        # possible single deletion, in both directions from a surviving root.
        adj = [[0]*self.n for _ in range(2)]
        for u, v in self.colour:
            adj[0][u] |= 1 << v
            adj[1][v] |= 1 << u
        for skip in range(self.n):
            for rows in adj:
                unseen = ((1 << self.n)-1) ^ (1 << skip)
                todo = unseen & -unseen
                while todo:
                    bit = todo & -todo
                    unseen ^= bit
                    todo = (todo | rows[bit.bit_length()-1]) & unseen
                assert not unseen

    def check(self, match, flow, pins):
        assert len(match) == self.n == len(set(match.values()))
        assert all((match[u] == v) == val for (u, v), val in pins.items())
        out = [0]*len(self.layers)
        inc = out.copy()
        for u, v in match.items():
            if self.colour[u, v]:
                out[u//self.m] += 1
                inc[v//self.m] += 1
        assert out == inc == [flow[i] for i in self.group]
        return sum(out)

    def fill(self, flow, required, forbidden, left, right, rng=None):
        """Complete prescribed edges in complete red and blue rectangles."""
        match = dict(required)
        assert len(set(match.values())) == len(match)
        assert not forbidden.intersection(match.items())
        bins = []
        for side, layers in enumerate((left, right)):
            used = {e[side] for e in required}
            forced_red = [0]*len(layers)
            for e in required:
                assert e[side] in layers[e[side]//self.m]
                forced_red[e[side]//self.m] += self.colour[e]
            red, blue = [], {}
            for j, vertices in enumerate(layers):
                free = [x for x in vertices if x not in used]
                if rng is not None:
                    rng.shuffle(free)
                k = flow[self.group[j]] - forced_red[j]
                assert 0 <= k <= len(free)
                red.append(free[:k])
                key = -1 if j in self.anchors else j
                blue.setdefault(key, []).extend(free[k:])
            bins.append((red, blue))
        (lr, lb), (rr, rb) = bins
        pairs = [(lr[j], rr[k]) for j, k in enumerate(self.next)]
        pairs.extend((lb[j], rb[j]) for j in lb)
        for rows, cols in pairs:
            assert len(rows) == len(cols)
            if rng is not None:
                rng.shuffle(cols)
            for d in range(len(forbidden)+1):
                edges = list(zip(rows, cols[d:]+cols[:d]))
                if not forbidden.intersection(edges):
                    match.update(edges)
                    break
            else:
                raise AssertionError("every cyclic shift was blocked")
        return match

    def check_flows(self):
        # Construct a real matching at every flow triple. Compare the resulting
        # support with a separate one-bit-per-switch subset-sum computation.
        support = 0
        for triple in product(range(self.m+1), repeat=3):
            match = {u: u % self.m + self.m*(self.next[j] if u % self.m <
                     triple[self.group[j]] else j)
                     for j, layer in enumerate(self.layers) for u in layer}
            w = self.check(match, triple, {})
            assert w == sum(h*x for h, x in zip(self.h, triple))
            support |= 1 << w
        dp = 1
        for h in self.h:
            for _ in range(self.m):
                dp |= dp << h
        assert dp == support and not (dp >> self.r & 1)
        assert ((dp >> (self.r-1)) & 7) == 5
        return bin(dp).count("1")

    def pin_trial(self, f, trial, rng):
        flow = [rng.randrange(1, self.m) for _ in self.h]
        witness = self.fill(flow, [], set(), self.layers, self.layers, rng)
        self.check(witness, flow, {})
        pins = {}
        for i in range(f):
            want = (trial >> i) & 1
            kind = (trial//(1 << f)+i) % 3
            candidates = [e for e, red in self.colour.items()
                          if e not in pins and (witness[e[0]] == e[1]) == want
                          and (2 if red else int(e[0]//self.m != e[1]//self.m)) == kind]
            if not candidates:
                candidates = [e for e in self.colour if e not in pins
                              and (witness[e[0]] == e[1]) == want]
            pins[rng.choice(candidates)] = want
        # Freezing one witness edge at each touched left endpoint suffices
        # even when a pin forbids its edge.
        frozen = {(u, witness[u]) for u, v in pins}
        reserved, free = [], []
        for side in (0, 1):
            used = {e[side] for e in frozen}
            order = [sorted(layer, key=lambda x: x not in used) for layer in self.layers]
            reserved.append([a[:2*f] for a in order])
            free.append([a[2*f:] for a in order])
        fixed = self.fill([f]*3, frozen, set(), *reserved)
        width = self.m-2*f
        assert width >= self.s+1 and len(fixed) == 2*f*sum(self.h)
        # Choose the modular witness with all free lanes in group c off.
        delta = self.r - f*sum(self.h)
        k = next(i for i in (0, 1) if self.h[i] % 2)
        mod = [0, 0, 0]
        mod[k] = (delta*self.h[k]) % 4
        totals = []
        for z in ([0]*3, [width]*3, mod):
            match = self.fill(z, [], set(), *free)
            match.update(fixed)
            totals.append(self.check(match, [f+x for x in z], pins))
        assert totals[0] < self.r < totals[1] and totals[0]+totals[1] == 2*self.r
        assert (totals[2]-self.r) % 4 == 0
        blocks = 0
        for j in range(self.anchors[2]+1, len(self.layers)):
            for start in range(0, width-2, 3):
                rows = free[0][j][start:start+3]
                cols = [match[u] for u in rows]
                balance, sign = {}, 1
                for perm in permutations(cols):
                    parity = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:]) % 2
                    sign *= (-1)**parity
                    for edge in zip(rows, perm):
                        assert not self.colour[edge] and edge not in pins
                        balance[edge] = balance.get(edge, 0) + (-1)**parity
                assert sign == -1 and not any(balance.values())
                blocks += 1
        assert blocks == (self.h[2]-1)*(width//3)
        return pins, blocks

    def check_prefixes(self, pins, rng):
        positive = {e for e, v in pins.items() if v}
        negative = set(pins)-positive
        available = [e for e in self.colour if e not in negative
                     and all(e[0] != u and e[1] != v for u, v in positive)]
        # Check two independently chosen rows and both diagonals of a
        # randomly selected allowed 2 by 2 rectangle in each prefix.
        for _ in range(5000):
            (u, v), (x, y) = rng.sample(available, 2)
            if (u != x and v != y and (u, y) in self.colour and (x, v) in self.colour
                    and (u, y) not in negative and (x, v) not in negative):
                break
        else:
            raise AssertionError("missing rectangle")
        for high in (False, True):
            centre = [self.s-1+high]*3
            for i in range(4):
                flow = centre.copy()
                req = positive.copy()
                if i == 3:
                    req.update(((u, v), (x, y)))
                else:
                    flow[i] += 1 if high else -1
                match = self.fill(flow, req, negative, self.layers, self.layers, rng)
                w = self.check(match, flow, pins)
                assert w != self.r and (w > self.r) == high
                if i == 3:
                    match[u], match[x] = y, v
                    assert self.check(match, flow, pins) == w


if __name__ == "__main__":
    rng = Random(41729)
    for s in (2, 3, 4, 6):
        g = Layers(s)
        g.check_connectivity()
        counts = g.check_flows()
        print(f"s={s} N={g.n} target={g.r} flows={(g.m+1)**3} attained={counts}")
        for f in range((s-2)//2+1):
            intervals = check_slopes(g.h, g.m-2*f)
            samples = 24 if f else 1
            prefix = s >= f+4
            for trial in range(samples):
                pins, blocks = g.pin_trial(f, trial, rng)
                if prefix:
                    g.check_prefixes(pins, rng)
            print(f"  pins={f} cases={samples} slope_intervals={intervals}"
                  f" K33_per_case={blocks} prefixes={prefix}")
