"""Small exhaustive checks for mod_four; also verify integer and capped modes."""
from collections import Counter
from itertools import product
from random import Random
from sys import argv

from mod_four import solve, spectrum


def truth(n, E):
    adj = [[] for i in range(n)]
    for i,j,w in E:
        adj[i].append((j,w))
    def walk(i, cols, s):
        if i==n:
            yield s
        else:
            for j,w in adj[i]:
                if j not in cols:
                    yield from walk(i+1,cols | {j},s+w)
    return set(walk(0,set(),0))


def trial(n,E,counts):
    values = truth(n,E)
    for mod in (None,4):
        table = spectrum(n,E,mod)
        assert set(table) == ({w%4 for w in values} if mod else values)
        for w,M in table.items():
            assert len(M)==n
            assert [E[e][0] for e in M]==list(range(n))
            assert {E[e][1] for e in M}==set(range(n))
            s=sum(E[e][2] for e in M)
            assert (s%4 if mod else s)==w
        counts['spectrum checks']+=1
    for r in range(4):
        res = solve(n,E,r)
        assert res.status==('YES' if any(w%4==r for w in values) else 'NO')
        counts[res.status]+=1
    counts['graphs']+=1


def main():
    totals = Counter()
    trial(0,[],totals)
    for a in product(range(-1,4),repeat=4):
        trial(2,[(i//2,i%2,w) for i,w in enumerate(a) if w>=0],totals)
    if '--full' in argv:
        for a in product(range(-1,2), repeat=9):
            trial(3,[(i//3,i%3,w) for i,w in enumerate(a) if w>=0],totals)
    rng = Random(39013)
    for n in range(3,8):
        for _ in range(70):
            E = [(i,j,rng.randrange(-4,6)) for i in range(n) for j in range(n)
                 if rng.random()<.33 or (i==j and rng.random()<.6)]
            if E:
                i,j,w = rng.choice(E)
                E.append((i,j,w+1))
            trial(n,E,totals)
    # Long DAG with a single return produces all integral values 0..n-1
    # and has a deletion set of size one. Forbid the zero-deletion shortcut.
    n=55
    E = ([(i,i,0) for i in range(n)]
         +[(i,i+1,1) for i in range(n-1)]
         +[(i,0,0) for i in range(1,n)])
    assert spectrum(n,E,None,0,tuple(range(n))) is None
    assert set(spectrum(n,E,None,1,tuple(range(n))))==set(range(n))
    print(totals, 'prefix', n)


if __name__=='__main__':
    main()
