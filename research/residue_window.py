"""Integer bounds and constructive arithmetic for the residue-window proof.

Research draft · Awaiting independent review. Only pin_bound is needed to
use the improved bound. The other routines reconstruct proof steps.
"""
from collections import Counter, deque
from dataclasses import dataclass
from math import gcd


@dataclass(frozen=True)
class Parameters:
    c: int
    L: int
    D: int
    p: int
    h: int
    cap: int


def parameters(n):
    if n < 0:
        raise ValueError("negative size")
    L = max(1, (2*n-1).bit_length())
    low, high = 0, max(n*L, 1)
    while low + 1 < high:
        mid = (low+high)//2
        if mid**3 * L.bit_length()**2 >= n*L:
            high = mid
        else:
            low = mid
    c = max(high, L)
    D = 2*c*(L.bit_length()+1)+1
    p = 2*D+1
    h = 96*p
    K = (2*h-1)*p + n*L//c + (p-1)*p + 32*p*p
    return Parameters(c, L, D, p, h, min(K, n))


def pin_bound(n):
    return parameters(n).cap


@dataclass(frozen=True)
class Window:
    p: int
    values: tuple
    b: int
    d: int
    centre: int

    def subset(self, target):
        """Realize a requested multiple near the center, by denomination."""
        p, b, d = self.p, self.b, self.d
        change = target - self.centre
        if abs(change) > 8*p*d or change % d:
            raise ValueError("outside proven window")
        v = max(self.values)
        back = {0: None}
        todo = deque([0])
        z = change % v
        while z not in back:
            u = todo.popleft()
            for x in self.values:
                for jump in (x, -x):
                    m = (u+jump) % v
                    if m not in back:
                        back[m] = (u, jump)
                        todo.append(m)
        terms = Counter({x: b for x in self.values})
        total = steps = 0
        while z:
            z, jump = back[z]
            terms[abs(jump)] += 1 if jump > 0 else -1
            steps += 1
            total += jump
        assert steps * len(self.values) * d <= 3*v
        assert (change-total) % v == 0
        terms[v] += (change-total)//v
        assert all(0 <= k <= 2*b for k in terms.values())
        assert sum(x*k for x, k in terms.items()) == target
        return terms


def interval(p, positive):
    """The earlier uniform-copy test may succeed on a smaller input."""
    if p < 1 or not positive or any(not 1 <= x <= p for x in positive):
        raise ValueError("expected a nonempty list with entries from 1 to p")
    freq = Counter(positive).most_common()
    for r, (x, size) in enumerate(freq, 1):
        b = (16*p+r-1)//r
        if size >= 2*b:
            values = tuple(v for v, _ in freq[:r])
            d = gcd(*values)
            W = b*sum(values)
            assert 16*p*d <= W <= 17*p*p
            return Window(p, values, b, d, W)
    return None


def reserve(modulus, gains):
    """Choose a growing list of disjoint switches, given their gains."""
    if modulus < 1:
        raise ValueError("positive modulus required")
    table = {0: ()}
    selected = []
    for i, gain in enumerate(gains):
        new = {(j+gain) % modulus: seq+(i,) for j, seq in table.items()}
        if new.keys() <= table.keys():
            continue
        selected.append(i)
        for j, seq in new.items():
            table.setdefault(j, seq)
    stabilizer = {c for c in range(modulus)
                  if all((c+j) % modulus in table for j in table)}
    assert stabilizer <= table.keys()
    assert len(selected) < modulus
    return selected, table, stabilizer


@dataclass(frozen=True)
class LayerWindow:
    p: int
    m: int
    pivot: int
    copies: int
    period: int
    d: int
    centre: int
    lo: int
    choices: dict
    extra: dict
    free: tuple

    def subset(self, target):
        """Return multiplicities of a subset producing the requested sum."""
        if abs(target - self.centre) > 8*self.p*self.d or target % self.d:
            raise ValueError("outside the guaranteed interval")
        upper = self.pivot*self.copies
        used = Counter()
        y = target
        for x in self.free:
            if y <= upper:
                break
            used[x] += 1
            y -= x
        assert self.lo <= y <= upper and y % self.d == 0
        additions = self.extra[y % self.period]
        y -= sum(additions)
        used.update(additions)
        assert y % self.period == 0 and 2*y >= upper
        row = self.choices[y % self.pivot]
        y -= sum(row)
        used.update(row)
        assert y >= 0 and y % self.pivot == 0
        used[self.pivot] += y//self.pivot
        assert y//self.pivot <= self.copies
        assert sum(x*n for x,n in used.items()) == target
        return used


def layered_interval(p, positive):
    """The linear-size guarantee of residue-window.md.

    The two cyclic groups need only p residues. We store explicit choices
    to keep the arithmetic checks independent of the decoder.
    """
    if p < 1 or len(positive) < 96*p or any(not 1 <= x <= p for x in positive):
        raise ValueError("need at least 96p entries between 1 and p")
    bins = {}
    for x in positive[:96*p]:
        bins.setdefault(1 << (x.bit_length()-1), []).append(x)
    m = max(g for g, items in bins.items() if len(items) >= 32*g)
    main = bins[m][:32*m]
    remaining = bins[m][32*m:] + [x for g in bins if g<m for x in bins[g]]
    assert len(remaining) >= 32*p
    freq = Counter(main)
    v, f = freq.most_common(1)[0]
    reach = {0: ()}
    for j in range(1, f//4+1):
        old = tuple(reach.items())
        for x, n in freq.items():
            if x != v and n >= 4*j:
                for r, terms in old:
                    reach.setdefault((r+x) % v, terms+(x,))
    # A union of cosets can have a smaller stabilizer than its generated group.
    period = next((a for a in sorted(reach) if a and
                   all((r+a) % v in reach for r in reach)), v)
    assert v % period == 0 and set(range(0, v, period)) <= reach.keys()
    assert f*v >= 13*m*period
    assert all(2*sum(seq) <= f*v and len(seq)*4 <= f for seq in reach.values())
    selected, residues, group = reserve(period, remaining)
    extra = {r: tuple(remaining[i] for i in ids) for r, ids in residues.items()}
    discard = set(selected)
    free = tuple(x for i,x in enumerate(remaining) if i not in discard)
    d = gcd(period, *group)
    assert set(range(0,period,d)) == group
    assert len(free) >= 31*p and all(x % d == 0 for x in free)
    low = (f*v+1)//2 + 2*m*(period-1)
    lo = ((low+d-1)//d)*d
    assert f*v-lo >= 2*m
    W = max(lo + 8*p*d, 16*p*d)
    assert 16*p*d <= W <= 32*p*p and W+8*p*d <= f*v+sum(free)
    return LayerWindow(p, m, v, f, period, d, W, lo, reach, extra, free)
