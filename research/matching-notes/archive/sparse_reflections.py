"""Section 78: a three-matching family with a large central gap."""
from math import gcd
from sys import argv


def build(k):
    if k < 40 or k % 4:
        raise ValueError("k must be a multiple of four at least 40")
    K = 3 * k
    E = [(i, (i + 1) % (2*K), i % 2) for i in range(2*K)]
    for side, axis in enumerate((1, k - 1)):
        mate = [(axis - i) % K for i in range(K)]
        for i in ((axis-1)//2, (axis-1)//2 + K//2):
            a, b, c, d = i, i+1, (i+k) % K, (i+1-k) % K
            assert mate[a] == b and mate[c] == d
            mate[a], mate[d], mate[c], mate[b] = d, a, b, c
        if side == 0:
            a, b, c, d = k+3, 2*k-2, k+4, 2*k-3
            assert mate[a] == b and mate[c] == d
            mate[a], mate[d], mate[c], mate[b] = d, a, b, c
        for i, j in enumerate(mate):
            assert i != j and mate[j] == i
            if i < j:
                E.append((2*i+side, 2*j+side, 1))
    return 2*K, tuple(E), K//2


def two_chord_witness(k, shift):
    n, E, _ = build(k)
    i = k + (3 if shift else 5)
    j = 2*k - (3 if shift else 4)
    a, b = i, 4*k-1-i
    assert i <= a < j <= b < n//2
    ids = [E.index((2*i, 2*j, 1)), E.index((2*a+1, 2*b+1, 1))]
    ids.extend(2*p for p in range(n//2) if not (i <= p <= a or j <= p <= b))
    ids.extend(2*p+1 for p in range(i, a))
    ids.extend(2*p+1 for p in range(j, b))
    return tuple(sorted(ids))


def check(k):
    n, E, t = build(k)
    assert len(E) == 3*n//2 and len({frozenset(e[:2]) for e in E}) == len(E)
    for group in (E[:n:2], E[1:n:2], E[n:]):
        assert sorted(v for e in group for v in e[:2]) == list(range(n))
    phi = [(1-2*(v%2))*(v//2) for v in range(n)]
    err = sorted((c-phi[x]-phi[y]) % k for x, y, c in E)
    assert err == [0]*(len(E)-2)+[1,k-1]
    assert t % k not in {0,1,k-1}
    totals = []
    for shift in (0, 1):
        M = two_chord_witness(k, shift)
        assert sorted(v for e in M for v in E[e][:2]) == list(range(n))
        totals.append(sum(E[e][2] for e in M))
    assert totals == [k,k+1] and gcd(*totals) == 1
    mates = {}
    for x, y, _ in E[n:]:
        mates[x], mates[y] = y, x
    for start in range(n):
        crossing = 2
        for length in range(1, n//2+1):
            x = (start + length - 1) % n
            crossing += -1 if (mates[x]-start) % n < length-1 else 1
            if length >= 2:
                assert crossing >= 4, (k, start, length, crossing)
    S = {v for v in range(n) if min(v//2 % k, - (v//2) % k) <= k//8}
    N = {v for a, b, _ in E for u, v in [(a,b), (b,a)] if u in S}
    assert len(S) <= n // 2 and len(N) <= len(S)+24
    return n * (n//2-1)


if __name__ == "__main__":
    ks = list(range(40, 321 if "--full" in argv else 73, 4))
    print("graphs", len(ks), "intervals", sum(map(check, ks)), "nonzero witnesses", 2*len(ks))
