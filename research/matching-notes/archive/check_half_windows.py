"""Cross-check direct windows, circular distances, parity gaps and certificates."""
from itertools import permutations, combinations
from random import Random
from half_windows import certificate, window_loads, completions


def facts(order,d,Q):
    n = len(order)
    m = n//2
    runs = tuple(order) * 2
    loads = [len(Q.intersection(runs[i:i+m])) for i in range(n)]
    assert loads == list(window_loads(order,Q))
    v = [i for i in range(n) if order[i] in Q]
    total = sum(min(i-j+n,j-i) for i,j in combinations(v,2))
    assert 2*total == n*d*d - sum((b-d)**2 for b in loads)
    u = [i for i in range(n) if order[(m+1)*i%n] not in Q]
    tiled = all((b-a)%2 == 1 for a,b in zip(u,u[1:]+[n+u[0]]))
    assert tiled == (max(loads) <= d) == (2*total == n*d*d-d)
    return tiled


def orders(n):
    if n<=7:
        for P in permutations(range(1,n)):
            if P[0]<P[-1]:
                yield (0,)+P
    else:
        rng=Random(n)
        for _ in range(24):
            yield tuple(rng.sample(range(n),n))


def check():
    counters = [0,0,0,0,0]
    for n in (5,7,9,11):
        for B in orders(n):
            A=tuple(range(n))
            counters[0] += 1
            for d in range(1,n//2):
                counters[1] += 1
                yes = False
                ext = [{},{}]
                for z in combinations(A,2*d):
                    Q = frozenset(z)
                    ok=[facts(C,d,Q) for C in (A,B)]
                    counters[2] += 1
                    yes |= all(ok)
                    for side in range(2):
                        if ok[side]:
                            for v in z:
                                ext[side].setdefault(Q-{v},set()).add(v)
                counters[3] += int(yes)
                for v in combinations(A,2*d-1):
                    Q=frozenset(v)
                    for i,C in enumerate((A,B)):
                        assert completions(C,d,Q)==ext[i].get(Q,set())
                for p in A:
                    Q,a,b = certificate(B,d,p)
                    assert len(Q)==2*d-1 and p not in Q
                    assert a!=p and b!=p and a in ext[0][Q] and b in ext[1][Q]
                    assert len(ext[0][Q])==len(ext[1][Q])==2
                    counters[4] += 1
    assert not completions(tuple((2*i)%9 for i in range(9)),2,{1,4,7})
    print("orders, layers, subsets, yes, certificates", counters)


if __name__ == "__main__":
    check()
