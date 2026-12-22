"""Small path, join, and reserve-window checks."""

import functools
import itertools
import random
from collections import Counter


def bits(s):
    while s:
        v = s & -s
        yield v.bit_length() - 1
        s -= v


def path_check(mx):
    counter = Counter()
    for l in range(mx + 1):
        for row in itertools.product(range(2), repeat=4 * l + 3):
            w = row[: 2 * l + 1]
            left = row[2 * l + 1 : 3 * l + 2]
            right = row[3 * l + 2 :]
            z = sum(w[::2]) - sum(w[1::2]) - left[0] - right[-1]
            L = [0]
            for i in range(l):
                L.append(L[-1] + w[2 * i] - w[2 * i + 1] + left[i + 1] - left[i])
            R = [0]
            for i in reversed(range(l)):
                R.append(R[-1] + w[2 * i + 2] - w[2 * i + 1] + right[i] - right[i + 1])
            R.reverse()
            counter["colorings"] += 1
            vals = {L[i] + R[j] for i in range(l + 1) for j in range(i, l + 1)}
            if z > 0 and z % 2 == 0 and z not in vals:
                counter["tight"] += 1
            for s in range(0, z, 2):
                counter["targets"] += 1
                lrec = {
                    x: i
                    for i, x in enumerate(L)
                    if x <= s and (i == 0 or x > max(L[:i]))
                }
                rrec = {
                    x: i
                    for i, x in enumerate(R)
                    if x <= s and (i == l or x > max(R[i + 1 :]))
                }
                pairs = [(lrec[x], rrec[s - x]) for x in lrec if s - x in rrec]
                assert s in vals and pairs and all(i <= j for i, j in pairs)
    return dict(counter)


def spectrum_oracle(w, ext):
    @functools.lru_cache(None)
    def spec(mask, outer):
        if not mask:
            return 1 if not outer else 0
        if mask.bit_count() < outer.bit_count():
            return 0
        x = mask & -mask
        v = x.bit_length() - 1
        s = 0
        for u in bits(mask - x):
            if w[v][u] >= 0:
                s |= spec(mask - x - (1 << u), outer) << w[v][u]
        for i in bits(outer):
            s |= spec(mask - x, outer - (1 << i)) << ext[v][i]
        return s

    return spec


def join_check(trials=3500):
    rand = random.Random(446)
    res = Counter()
    for _ in range(trials):
        n = rand.randrange(4, 11)
        t = rand.randrange(n // 2)
        a = n - 2 * t
        density = rand.random()
        w = [
            [rand.randrange(2) if rand.random() < density else -1 for _ in range(n)]
            for _ in range(n)
        ]
        ext = [[rand.randrange(2) for i in range(a)] for j in range(n)]
        if rand.random() < 0.25:
            ext = [[v[0]] * a for v in ext]

        spec = spectrum_oracle(w, ext)
        costs = []
        for j in range(a // 2 + 1):
            s = 0
            for unused in itertools.combinations(range(a), 2 * j):
                s |= spec((1 << n) - 1, (1 << a) - 1 - sum(1 << i for i in unused))
            if not s:
                break
            costs.append(list(bits(s)))
        if len(costs) <= 1:
            continue
        res["nontrivial"] += 1
        res["h=" + str(len(costs) - 1)] += 1
        assert all(b - a <= 3 for a, b in zip(costs[0], costs[0][1:]))
        for swap in range(2):
            test = [
                sorted((n + a) // 2 - j - c for c in arr) if swap else arr
                for j, arr in enumerate(costs)
            ]
            f = [arr[0] for arr in test]
            assert all(x + z >= 2 * y for x, y, z in zip(f, f[1:], f[2:]))
            for k in range((n + a) // 2 + 1):
                if any(f[j] >= k + 2 * j for j in range(1, len(f))):
                    res["single_side"] += 1
                    witness = any(x <= k and (k - x) % 2 == 0 for x in test[0])
                    assert (k in test[0]) == witness
                    if any(x < k and (k - x) % 2 == 0 for x in test[0]):
                        res["fills"] += 1
        spec.cache_clear()
    return dict(res)


def long_join_check(trials=680):
    # Planted low matching with one long path plus optional chords.
    rand = random.Random(7446)
    res = Counter()
    for _ in range(trials):
        m = rand.randrange(5, 9)
        n = 2 * m
        a = 2
        ext = [[rand.randrange(2) for i in range(a)] for j in range(n)]
        ext[0][0] = ext[n - 1][1] = 0
        w = [[-1] * n for i in range(n)]
        for i in range(n - 1):
            w[i][i + 1] = 1 - i % 2
        for i in range(n):
            for j in range(i + 2, n):
                if rand.random() < 0.022:
                    w[i][j] = rand.randrange(2)

        spec = spectrum_oracle(w, ext)
        arr = list(bits(spec((1 << n) - 1, 3)))
        f1 = next(bits(spec((1 << n) - 1, 0)))
        for k in range(f1 - 1):
            res["targets"] += 1
            assert (k in arr) == any(x <= k and (k - x) % 2 == 0 for x in arr)
            if any(x < k and (k - x) % 2 == 0 for x in arr):
                res["fills"] += 1
        spec.cache_clear()
    return dict(res)


def reserve_test(B):
    import math

    res = Counter()
    for mask in range(1, 1 << B):
        T = [i + 1 for i in bits(mask)]
        g = math.gcd(*T)
        # Only terms of value <=B^2+B are needed. Repetition bound is automatic.
        val = 1
        for i in range(B * B + B):
            if any(i >= w - 1 and ((val >> (i + 1 - w)) & 1) for w in T):
                val |= 1 << (i + 1)
        assert all(
            bool(val >> i & 1) == (i % g == 0) for i in range(B * B, B * B + B + 1)
        )
        res["sets"] += 1
    return dict(res)


if __name__ == "__main__":
    print("path", path_check(4), flush=True)
    print("join", join_check(), flush=True)
    print("reserve", reserve_test(12), flush=True)
    print("long", long_join_check(), flush=True)
