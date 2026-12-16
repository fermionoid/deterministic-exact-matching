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
    low, high = 0, max(n, 1)
    while low + 1 < high:
        mid = (low+high)//2
        if mid**3 * L**2 >= n:
            high = mid
        else:
            low = mid
    c = high
    D = 2*c*L+1
    p = 2*D+1
    h = 64*p*(2*p-1).bit_length()
    K = (2*h-1)*p + n*L//c + (p-1)*p + 17*p*p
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
    """The multiplicity condition can hold with fewer than h given terms."""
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
