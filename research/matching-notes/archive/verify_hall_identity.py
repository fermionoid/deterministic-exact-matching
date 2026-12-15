"""Independent brute checks for the signed chain sum and conditional Grams."""
from collections import Counter
from itertools import permutations, product
from random import Random
from hall_chains import Relation, bits, size, gram


def subsets(mask):
    x = mask
    while True:
        yield x
        if not x:
            return
        x = (x-1) & mask


def possible(a, b, adj):
    if size(a) != size(b):
        return False
    return any(all(adj[u] & v for u, v in zip(bits(a), p))
               for p in permutations(bits(b)))


def identities():
    n = 0
    for a, b in product(range(4), repeat=2):
        x, y = (1 << a)-1, ((1 << b)-1) << a
        for rows in product(list(subsets(y)), repeat=a):
            adj = dict(zip(bits(x), rows))
            h = Relation(x, y, adj)
            for left, right in product(subsets(x), subsets(y)):
                assert h.value(left, right) == possible(left, right, adj)
                n += 1
    print("Hall indicators", n, flush=True)


def grams():
    rng = Random(5783)
    cases = 0
    for n, m, k in product(range(1, 4), range(1, 4), range(4)):
        a, b = (1 << n)-1, ((1 << m)-1) << n
        c = ((1 << k)-1) << (m+n)
        for _ in range(12):
            adj = {x: (rng.getrandbits(n+m+k) & (b | c) if x & a else
                       rng.getrandbits(n+m+k) & c) for x in bits(a | b)}
            mid, ext = Relation(a, b, adj), Relation(a | b, c, adj)
            keep = rng.getrandbits(n+m) & rng.getrandbits(n+m)
            take = rng.getrandbits(n+m) & ~keep
            actual = gram(ext, mid, keep, take)
            table = Counter()
            for p, q in product(subsets(a), subsets(b)):
                if (p | q) & keep or take & ~(p | q) or not possible(p, q, adj):
                    continue
                f = ext.features((a | b) ^ (p | q))
                table.update(product(f, repeat=2))
            assert dict(table) == {(i, j): v for i in actual
                                   for j, v in actual[i].items()}
            cases += 1
    print("conditional Gram matrices", cases)


if __name__ == "__main__":
    identities()
    grams()
