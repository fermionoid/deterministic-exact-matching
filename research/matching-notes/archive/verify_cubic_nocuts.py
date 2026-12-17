"""Finite checks for cubic_nocuts.md. Run with Python 3.9+ without -O."""

from collections import Counter
from itertools import product


P = 13
LAMBDA = (3, 0, 9, 9, 10, 8, 4)
INV_TWO = 7


def edge(a, b):
    return (a, b) if a < b else (b, a)


def local_matchings(lengths, chords):
    """Each slot is one path. A gate covers its endpoint from outside."""
    n = 2 * sum(lengths)
    neighbors = [[] for _ in range(n)]
    gates = []
    start = 0
    for size in lengths:
        stop = start + 2 * size
        gates.extend((start, stop - 1))
        for a in range(start, stop - 1):
            neighbors[a].append(a + 1)
            neighbors[a + 1].append(a)
        start = stop
    assert sorted(v for pair in chords for v in pair) == list(range(n))
    for a, b in chords:
        assert a != b and a % 2 == b % 2
        assert not any(lo <= a <= hi and lo <= b <= hi
                       for lo, hi in zip(gates[::2], gates[1::2]))
        neighbors[a].append(b)
        neighbors[b].append(a)

    def search(free, used):
        if not free:
            yield used
            return
        a = min(free)
        for b in neighbors[a]:
            if b in free:
                yield from search(free - {a, b}, used | {edge(a, b)})

    for mask in product((0, 1), repeat=len(gates)):
        covered = {v for v, bit in zip(gates, mask) if bit}
        for matching in search(set(range(n)) - covered, set()):
            active = [(a, a + 1) not in matching for a in range(0, n, 2)]
            yield mask, active, matching


def rail_states(length):
    """Construct actual half-slot paths, in their physical left-to-right order."""
    base = 2 * length
    chords = [(0, base), (base - 1, 2 * base - 1)]
    for i in range(length - 1):
        chords.append((2 * i + 1, base + 2 * (length - 2 - i) + 1))
        chords.append((base + 2 * (length - 1 - i), 2 * (i + 1)))
    states = Counter()
    for gates, active, _ in local_matchings((length, length), chords):
        levels = {active[i] + active[-1 - i] for i in range(length)}
        assert len(levels) == 1
        k = levels.pop()
        a, b, c, d = gates
        assert a + d == b + c <= k
        states[gates, k] += 1

    # Independent count by choosing wrap chords then matching consecutive levels.
    predicted = Counter()
    for gates in product((0, 1), repeat=4):
        a, b, c, d = gates
        for first, second in product((0, 1), repeat=2):
            if max(a, c) + first > 1 or max(b, d) + second > 1:
                continue
            if a + d != b + c:
                continue
            k = a + d + first + second
            predicted[gates, k] += (1, 2 ** (length - 2), 2 ** (length - 1))[k]
    assert states == predicted
    shut = (0, 0, 0, 0)
    assert [states[shut, k] for k in range(3)] == [1, 2 ** (length - 1),
                                                 2 ** (length - 1)]
    return states


def four_states():
    # Physical slots are [X0], [X3], [X1, X2]. Only X1 and X2 are consecutive.
    chords = [(0, 4), (6, 2), (1, 7), (5, 3)]
    states = Counter()
    for gates, active, matching in local_matchings((1, 1, 2), chords):
        u3, v3, u4, v4, u6, v6 = gates
        a, b, c, d = (int(edge(*pair) in matching) for pair in chords)
        x = int((5, 6) in matching)
        delta = sum(active)
        adjusted = delta + 9 * u3 - 10 * v3 + 10 * u4 - 8 * v4 + 4 * u6 - 3 * v6
        e = 3 * x + 3 * u4 + 4 * b
        assert adjusted == e + 13 * (c + d - a - b)
        assert e in (0, 3, 4, 6)
        if not any(gates) and delta == 3:
            assert matching == {(0, 4), (1, 7), (2, 3), (5, 6)}
        states[gates, delta, e] += 1
    shut = Counter()
    for (gates, delta, _), count in states.items():
        if not any(gates):
            shut[delta] += count
    assert shut == {0: 1, 3: 1, 4: 1}
    return states


def check_joint(rails, four):
    distinct = 0
    accepted = Counter()
    for (hg, i), (big, j), (small, delta, e) in product(rails, rails, four):
        u0, v0, u1, v1 = hg
        u2, v2, u5, v5 = big
        u3, v3, u4, v4, u6, v6 = small
        u = (u0, u1, u2, u3, u4, u5, u6)
        v = (v0, v1, v2, v3, v4, v5, v6)
        z = sum(LAMBDA[k] * (u[k] - v[k - 1]) for k in range(7))
        residue = (z + delta) % P
        assert residue == (3 * u0 + 4 * v1 + 4 * u5 + e) % P
        distinct += 1
        if i + j == 2 and residue == 3 - i:
            assert (i, j) == (0, 2)
            # The low-cost interval argument forces all gates shut.
            if not any(u) and not any(v):
                accepted[i, j, delta] += 1
    assert accepted == {(0, 2, 3): 1}
    return distinct


def check_parameters(n, m, degree, r):
    assert 1 <= r <= n <= m and r % 2 and degree >= 1
    q = max(n + 1, 2 * degree + 2)
    q += q % 2
    d = P * (q + 3)
    t = P * ((q + 2) * n + r)
    s = 12 * m
    assert q >= 4 and t >= 91 and t % 2 and t <= n * d
    first = [x for x in (2, 3, 4, 5, 6, 1) for _ in range(2 * m)]
    rho = first + [(1 - x) % P for x in first]
    assert Counter(rho) == {x: 2 * m for x in range(P) if x != 7}
    core, head, tail = Counter(), Counter(), Counter()
    pos = 0
    for j, residue in enumerate(rho):
        size = d + residue - rho[j - 1]
        core.update((pos + k) % P for k in range(size))
        if j < 2 * n:
            start = (-pos) % P
            assert size >= d and start + P * (q + 1) + 6 < size
            for a in range(q + 1):
                left, right = start + P * (q - a) + 7, start + P * (q + 1) + 6
                assert (pos + left) % P == 7 and (pos + right) % P == 6
                assert right - left == P * (a + 1) - 1
        pos += size
        assert pos % P == residue
        v = q + (2 if j % s < m else 3)
        w = 1 + P * v
        length = P * w * (t + 2)
        head.update((pos + k) % P for k in range(w))
        tail.update((pos + length - 1 - k) % P for k in range(w))
        assert length - 2 * w + 1 > (t + 3) * w
        if j == 0:
            cuts = []
            for i, lam in enumerate(LAMBDA):
                lower = (i + 1) * (t + 6) * w
                step = lower + (lam - INV_TWO - pos - lower) % P
                assert (step + pos + INV_TWO) % P == lam
                cuts.append(step)
            starts = [w - 1] + [c + 1 for c in cuts]
            ends = cuts + [length - w]
            assert all(b - a > (t + 3) * w for a, b in zip(starts, ends))
        pos += length
    for x in range(P):
        assert core[x] == 24 * m * (q + 3)
        assert core[x] - 2 * m * (x == 7) == head[(1 - x) % P]
        assert core[x] - 2 * m * (x == 6) == tail[(-1 - x) % P]
    assert min(head.values()) > 4 * (q + 4)
    assert min(tail.values()) > 4 * (q + 4)
    assert all(k // 2 + 1 < s for k in range(1, s + 1))
    assert P * (q + 3) * (n - 1) < P * (q + 2) * n
    M = pos
    h = 3 * M + 1
    H = h + M // 2 - t - 1
    K = M + 2 * h + 2 * H + 4
    assert M % (2 * P) == 0 and M >= 24 * t and H > h
    assert K % 4 == 0 and K // 2 == t + 2 * H + 3
    assert M + H + 4 < K // 2 < 2 * h + H
    assert [(K // 2 - i * h - (2 - i) * H) % P for i in range(3)] == [3, 2, 1]
    return K


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the mathematical checks.")
    rails = rail_states(2)
    for length in range(3, 9):
        assert rail_states(length).keys() == rails.keys()
    four = four_states()
    states = check_joint(rails, four)
    assert len({(2 * i) % 7 for i in range(7)}) == 7
    cases = [(1, 1, 1, 1), (1, 2, 2, 1), (2, 2, 1, 1), (3, 3, 1, 3),
             (4, 7, 3, 1), (5, 5, 1, 5), (5, 17, 8, 3), (9, 10, 2, 9)]
    sizes = [check_parameters(*case) for case in cases]
    print("Rail lengths 2..8 verified. Joint gate states checked:", states)
    print("Parameter sets checked:", len(cases), "minimum K:", min(sizes))
    print("All checks passed.")


if __name__ == "__main__":
    main()
