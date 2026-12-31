"""Exhaustive affine offsets and an independent weight DP on 16-bit examples."""
from collections import Counter
from itertools import combinations

def rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            i = x.bit_length()-1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)

def dp_types(cols, a):
    heavy = sorted({x for x in cols if x.bit_count() >= 2})
    index = {x:j for j,x in enumerate(heavy)}
    updates = [sum((1<<index[x]) for x in heavy if x >> i & 1) for i in range(a)]
    def weights(offset):
        m = Counter(cols)
        ones = Counter(x for i,x in enumerate(cols) if offset >> i & 1)
        states = {(0, ones[0])}
        for i,update in enumerate(updates):
            x = 1 << i
            states = {(mask ^ (update if choice else 0), wt + (m[x]-ones[x] if choice else ones[x]))
                      for choice in (0,1) for mask,wt in states}
        return {wt + sum(m[x]-ones[x] if mask >> index[x] & 1 else ones[x] for x in heavy)
                for mask,wt in states}
    return weights, len(heavy)

def audit(cols,a):
    N = len(cols)
    assert N%2 == 0 and cols[:a] == [1<<i for i in range(a)]
    rows = [sum((1<<j) for j,x in enumerate(cols) if x >> i & 1) for i in range(a)]
    code = [0]
    for r in rows:
        code += [x ^ r for x in code]
    products = [x & y for x,y in combinations(rows,2)]
    is_tri = all(not ((x & y & z).bit_count() & 1) for x in rows for y in rows for z in rows)
    f, nh = dp_types(cols,a)
    if is_tri:
        assert rank(products) <= N-2*a and nh <= (1<<rank(products))-1
    good = 0
    # Compare every offset up to translation by codewords, then every base point.
    for d in range(0,1<<N,1<<a):
        weights = [(d ^ x).bit_count() for x in code]
        assert set(weights) == f(d)
        const = len({w % 8 for w in weights}) == 1
        if const:
            good += 1
            assert is_tri
        for t,w in enumerate(weights):
            assert const == all((weights[t ^ s]-w)%8 == 0 for s in range(1<<a) if s.bit_count()<=3)
    print('dim',a,'N',N,'types',nh,'product rank',rank(products),'mod8-constant cosets',good,'/',1<<(N-a))

if __name__ == '__main__':
    audit([1,2,4,8]+[x for x in range(16) if x.bit_count()!=1],4)
    audit([1,2,4,8,16,32,1,2,4,8,16,32,7,7,7,7],6)
    audit([1,2,4,8,16,32,1,2,4,8,16,32,7,7,7,3],6)
    audit([0,0,0,0],0)
    # An affine counterexample to checking only two basis directions at once.
    print('two directions insufficient', [sum(((x & (s^7)).bit_count()&1) for x in range(8))
                                        for s in range(8)])
