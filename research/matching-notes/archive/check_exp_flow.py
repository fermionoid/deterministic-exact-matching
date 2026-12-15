from itertools import combinations, product, permutations
from random import Random
from collections import Counter
from exp_flow import signed_moments, sidon_tags


def exhaustive(n, edges, order):
    adj = [[] for _ in range(n)]
    for i, j, c, a, b in edges:
        adj[i].append((j, c, a, 1 << b))
    H = [[0]*(order+1) for _ in range(n//2+1)]
    count = [0]*len(H)

    def rec(s, k, w, q):
        if not s:
            count[k] += 1
            for l in range(order+1):
                H[k][l] += w*q**l
            return
        i = (s & -s).bit_length()-1
        for j, c, a, b in adj[i]:
            if s >> j & 1:
                sign = (-1)**(bin(s & ((1 << j)-1)).count("1")-1)
                rec(s ^ (1 << i) ^ (1 << j), k+c, w*sign*a, q+b)
    rec((1 << n)-1, 0, 1, 0)
    return H, count


def verify(n, E, J, stats):
    H, count = exhaustive(n, E, J)
    stats["graphs"] += 1
    stats["matchings"] += sum(count)
    for r, h in enumerate(H):
        vals = signed_moments(n, E, r, J)
        assert vals == tuple(h)
        stats["layers"] += 1
        if 0 < count[r] <= J+1:
            assert any(vals[:count[r]])
        if count[r] and not h[0]:
            stats["hidden"] += 1
    return H


if __name__ == "__main__":
    rng = Random(1729)
    s = Counter()
    for n in (0, 1, 2, 3, 4):
        pairs = list(combinations(range(n), 2))
        for labels in product(range(3), repeat=len(pairs)):
            E = [(u, v, c-1, 1, i+1)
                 for i, ((u, v), c) in enumerate(zip(pairs, labels)) if c]
            verify(n, E, 3, s)
    for n in (6, 8, 10):
        for z in range(100):
            E = [(i, j, rng.randrange(2), rng.choice([-3, -1, 1, 2]),
                  2*k+c) for k, (i, j) in enumerate(combinations(range(n), 2))
                 for c in range(2) if rng.random() < .32]
            verify(n, E, 4, s)
        for z in range(16):
            E = [(i, j, i%2 if j==i+1 else (1 if (i,j)==(0,n-1) else rng.randrange(2)))
                 for i, j in combinations(range(n), 2) if j-i in (1,n-1) or rng.random()<.47]
            verify(n, sidon_tags(n,E), 3, s)
    # Rank one frequency grid on K_{r,r} achieves the binomial lower bound.
    for r in range(2, 6):
        E = [(i, j+r, 0, 1, 1+i*r+j) for i in range(r) for j in range(r)]
        H = verify(2*r, E, r*(r-1)//2, s)
        assert not any(H[0][:-1]) and H[0][-1]
    tags = [7,5,8,2,11,6,9,3,12,1,10,4,13]
    E = [(i,j,int(i<=1 and j in (2,3)),1,b)
         for (i,j), b in zip([ij for ij in combinations(range(6),2)
                             if ij not in [(2,3),(4,5)]],tags)]
    H = verify(6, E, 4, s)
    assert not any(H[1][:-1]) and H[1][-1]
    print("six vertex target", H[1], s)
