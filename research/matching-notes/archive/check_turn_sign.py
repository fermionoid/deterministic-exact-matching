"""Exact comparison with direct endpoint signs and all transition sublists."""
from itertools import combinations
from math import prod
from random import Random
from double_word import dominoes
from turn_sign import find, spectrum, orbit


def sign(a):
    return (-1)**sum(v > w for j, w in enumerate(a) for v in a[:j])


def direct(word, ref, cap):
    d = orbit(word)
    m = len(d)
    ans = [[spectrum0() for _ in range(m+1)] for _ in range(0, cap+1, 2)]
    peak = [-1]*(m+1)
    positive = [0]*(m+1)
    seen = [set() for _ in range(m+1)]
    w = [a//2 for a, b, _ in d]
    f = [int(a > b) for a, b, _ in d]
    for x in range(1 << m):
        X = frozenset(d[i][2] for i in range(m) if x >> i & 1)
        if dominoes(word, set(word)-X) is None:
            continue
        t = len(X)
        seen[t].add(X)
        bits = [int(v in X ^ ref) for a, b, v in d]
        diff = [bits[j]-bits[j-1] for j in range(m)]
        T = [j for j in range(m) if diff[j]]
        assert len(T) % 2 == 0
        points = sorted(word.index(v) for v in X ^ ref)
        endpoints = [h for k in points
                     for h in (k, len(word)-1-word[::-1].index(word[k]))]
        s = sign(endpoints)
        z = [int(v in X ^ ref) for _, _, v in d]
        p = [int(d[i][1] > d[(i+1) % m][0]) ^ int(i == m-1) for i in range(m)]
        phase = sum(2*p[i]*z[i]+f[i]*(z[i-1]+z[i]) for i in range(m))

        def gram(B):
            return prod(abs((i-j)*(w[i]-w[j])) for i, j in combinations(B, 2))
        if len(T) > peak[t]:
            peak[t] = len(T)
            positive[t] = 0
        if len(T) == peak[t]:
            positive[t] += gram(T)
        for r in range(0, min(cap, len(T))+1, 2):
            for B in combinations(T, r):
                scalar = s * (-1)**(r//2) * prod(diff[j] for j in B)
                scalar *= sign([w[j] for j in B])*gram(B)
                exponent = (phase-sum(f[j] for j in B)) % 4
                ans[r//2][t][exponent % 2] += scalar*(1-(exponent & 2))
    for t in range(m+1):
        if 0 <= peak[t] <= cap:
            assert ans[peak[t]//2][t] == [positive[t], 0]
    return ans, seen, peak


def spectrum0():
    return [0, 0]


def samples(m, rng):
    order = list(range(1, m))
    rng.shuffle(order)
    ends = [2*i+rng.randrange(2) for i in [0]+order]
    word = [None]*(2*m)
    for i, j in enumerate(ends):
        word[j ^ 1] = word[ends[(i+1) % m]] = i
    return tuple(word)


def check():
    assert find((3,0,2,3,1,2,0,1), 1, reference={0}) == {3}
    assert find((4,0,2,3,1,2,0,1,3,4), 1, reference={1}) in ({1}, {2}, {4})
    failure = (4,0,4,3,1,0,2,1,3,2)
    assert find(failure, 1, 2, {3}) is None
    assert find(failure, 1, 4, {3}) in ({1}, {2})
    rng = Random(239)
    tested = recovered = no = solutions = complex_count = 0
    for m, n, cap in [(1, 4, 0), (2, 8, 2), (3, 18, 2), (4, 19, 4),
                      (5, 7, 4), (6, 4, 4), (7, 9, 2), (8, 6, 2)]:
        for it in range(n):
            word = samples(m, rng)
            ref = frozenset(j for j in range(m) if it % 2 and rng.randrange(2))
            expected, seen, peak = direct(word, ref, cap)
            solutions += sum(map(len, seen))
            for r in range(0, cap+1, 2):
                actual = spectrum(word, r, ref)
                assert actual == list(map(tuple, expected[r//2])), (
                    word, ref, r, actual, expected[r//2])
                complex_count += sum(b != 0 for a, b in actual)
                tested += len(actual)
            for t in (range(m+1) if m < 5 else [rng.randrange(m+1)]):
                if peak[t] > cap:
                    continue
                result = find(word, t, max(0, peak[t]), ref)
                if result is None:
                    assert not seen[t]
                    no += 1
                else:
                    assert result in seen[t]
                    recovered += 1
    print("coefficients", tested, "nonreal", complex_count, "solutions", solutions,
          "witnesses", recovered, "no", no)


if __name__ == "__main__":
    check()
