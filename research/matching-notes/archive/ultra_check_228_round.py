"""Stress two layers of joint rounding. Unit xi, arbitrary rational costs."""
from fractions import Fraction as Q
from random import Random
from itertools import combinations
from collections import Counter

R = Random(220228)
C = Counter()


def add(Ps):
    return (sum(p[0] for p in Ps), sum(p[1] for p in Ps), tuple(Ps))


def midpoint(p, q, a):
    return (p[0] + a*(q[0]-p[0]), p[1]+a*(q[1]-p[1]), (p,q))


def choose(A, old, m):
    y0 = min(p[1] for p in A)
    assert max(p[1] for p in A) <= y0 + 1
    v = y0 + Q(int((old[1] - y0)*(m+1)), m+1)
    assert old in A
    candidates = [midpoint(p,p,0) for p in A if p[1] >= v]
    for p,q in combinations(A,2):
        if (p[1]-v)*(q[1]-v) < 0:
            candidates.append(midpoint(p,q,(v-p[1])/(q[1]-p[1])))
    opt = min(candidates,key=lambda e: e[0])
    assert opt[0] <= old[0] and opt[1] > old[1] - Q(1,m+1)
    C['grid optima'] += 1
    if opt[2][0] is not opt[2][1]:
        C['mixed'] += 1
    return opt


def back(options):
    # Only the recorded pairs are used. Optimize the box by fractional knapsack.
    base = []
    ratios = []
    for i,(_, _, (p,q)) in enumerate(options):
        if p[0] > q[0]:
            p,q = q,p
        if p[0] == q[0]:
            p = max([p,q],key=lambda a: a[1])
            C['same cost'] += 1
        elif q[1] > p[1]:
            ratios.append(((q[1]-p[1])/(q[0]-p[0]), i, q))
        base.append(p)
    budget, floor = add(options)[:2]
    room = budget - add(base)[0]
    assert room >= 0
    bonus = 0
    for _, i, q in sorted(ratios, reverse=True):
        p = base[i]
        dx = q[0]-p[0]
        if dx > room:
            bonus = room*(q[1]-p[1])/dx
            if bonus:
                C['nonintegral vertices'] += 1
            break
        base[i] = q
        room -= dx
    opt = add(base)
    assert opt[0] <= budget and opt[1]+bonus >= floor and 0 <= bonus < 1
    return base


def atom():
    x = Q(R.randint(-4,4), R.choice([1,3,17,2**71+9])) * R.choice([1,3,10**30])
    return (x,Q(R.randint(-24,24),100),None)


def test(N):
    data = [[atom() for j in range(4)] for _ in range(N)]
    target = add([s[0] for s in data])
    labels = [[choose(s, p, N) for p in s] for s in data]
    first = add([s[0] for s in labels])
    assert first[0] <= target[0] and first[1] > target[1]-1
    second = []
    for i in range(0,N,2):
        bags = labels[i:i+2]
        pairs = [add([s[j] for s in bags]) for j in range(4)]
        second.append(choose(pairs, pairs[0], len(labels)))
    opt = add(second)
    assert opt[0] <= first[0] and opt[1] > first[1]-1
    locked = [b for pair in back(second) for b in pair[2]]
    answer = back(locked)
    assert all(p in s for p,s in zip(answer,data))
    out = add(answer)
    assert out[0] <= opt[0] <= target[0] and out[1] > target[1]-4
    C['two-stage cases'] += 1


if __name__ == '__main__':
    for n in (2,4,7,15):
        for _ in range(250):
            test(n)
    u,v = (Q(0),Q(0),None),(Q(1),Q(1),None)
    options = [midpoint(u,v,Q(1,2))]*9
    assert add(back(options))[:2] == (4,4)
    print(dict(sorted(C.items())))

