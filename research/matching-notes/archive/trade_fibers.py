"""Check the first signed moment of a whole knapsack fiber."""
from itertools import combinations
from collections import Counter
import sys


def cases(limit, max_size, start=1, prefix=()):
    if prefix:
        yield prefix
    if max_size:
        for c in range(start, 2*limit+1):
            cost = (c+1)//2
            yield from cases(limit-cost, max_size-1, c,
                             prefix+((cost, 1 if c % 2 else -1),))


def count_sets(a):
    out = Counter({0: 1})
    for w, _ in a:
        out.update({b+w:n for b,n in out.items()})
    return out


def terms(a, b):
    cur = {0: 1}
    for w, s in a:
        for d in sorted(cur, reverse=True):
            if d+w <= b:
                cur[d+w] = cur.get(d+w, 0)+cur[d]*s
    return cur.get(b, 0)


def test(limit, size):
    stats = Counter()
    worst = 0
    col = 0
    best = {}
    for a in cases(limit, size):
        if a[0][0] != 1:
            continue
        # Changing s_i by (-1)**w_i multiplies the sign by (-1)**b.
        if sum(s for w, s in a if w == 1) < 0:
            continue
        n = sum(x[0] for x in a)
        possible = set(count_sets(a))
        left = {b for b in possible if 2*b <= n}
        sz = list(range(len(a)))
        for j in range(len(a)+1):
            if not left:
                break
            active = left.copy()
            found = set()
            seen = set()
            dissoc = set()
            for q in combinations(sz, j):
                keys = tuple(a[i] for i in q)
                if keys in seen:
                    continue
                seen.add(keys)
                rest = [x for i, x in enumerate(a) if i not in q]
                b0 = sum(w for w, s in keys)
                dsum = count_sets(keys)
                for b in sorted(active):
                    if b < b0:
                        continue
                    if terms(rest, b-b0):
                        if j >= 2 and len(dsum) < 1 << j:
                            col += 1
                        else:
                            dissoc.add(b)
                        found.add(b)
                        if (1 << j)/(n+1) > worst:
                            worst = (1 << j)/(n+1)
                            print('new ratio',worst,a,b,j,flush=True)
                        if j not in best or n < best[j][0]:
                            best[j] = (n, a, b)
                            print('min n',j,n,flush=True)
            if found - dissoc:
                print("NO DISSOCIATED",a,j,found-dissoc,flush=True)
                return
            left -= found
            stats[j] += len(found)
        assert not left
    print(stats,col,best)


if __name__ == '__main__':
    test(int(sys.argv[1]), int(sys.argv[2]))
