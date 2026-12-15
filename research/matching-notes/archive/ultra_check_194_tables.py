"""Verify the fixed integer counterexample, then check full tables in exact arithmetic."""
from fractions import Fraction as Q
from functools import reduce
from random import Random

D = (42,54,58,98,130,140,145,146,156,223,228,252,263,279)
W = sum(D)
r = W//2
n = len(D)
M = 1 << n
full = M-1
inf = float("inf")


def sums(a):
    z = [0]
    for v in a:
        z.extend([t+v for t in z])
    return z


T = sums(D)
assert W == 2214 and r == 1107 and r not in T
assert sum(sorted(D)[-3:]) < r
S = [[tuple(s for s,t in enumerate(T) if t == r+(1-2*b)*d)
      for b in (0,1)] for d in D]
for j,(a,b) in enumerate(S):
    assert a and reduce(int.__or__,a) == full ^ (1 << j)
    assert reduce(int.__and__,a) == 0
    assert set(b) == {s ^ full for s in a}
    for i in range(n):
        if i != j:
            for side in (a,b):
                assert {s>>i&1 for s in side} == {0,1}


def check(w, integer=False):
    costs = sums(w)
    Z = [inf]*(W+1)
    U = [[inf]*(W-d+1) for d in D]
    for s,(t,c) in enumerate(zip(T,costs)):
        Z[t] = min(Z[t],c)
        missing = full ^ s
        while missing:
            e = missing & -missing
            row = U[e.bit_length()-1]
            row[t] = min(row[t],c)
            missing -= e

    def cap(j,b,maximize):
        # Fractional knapsack on the (j,b) face.
        left = r-b*D[j]
        cost = b*w[j]
        for k in sorted(range(n),key=lambda k:Q(w[k],D[k]),reverse=maximize):
            if k == j:
                continue
            used = min(left,D[k])
            cost += Q(w[k]*used,D[k])
            left -= used
        assert left == 0
        return cost

    C = Q(sum(w),2)
    maxcost,i,tau = min((cap(j,b,True),j,b) for j in range(n) for b in (0,1))
    v = min(C,maxcost)
    if integer:
        q = sorted(map(abs,w),reverse=True)
        assert q[0] > sum(q[1:]) and q[1] > sum(q[2:])
        v = v//1
    Z[r] = v
    for j,d in enumerate(D):
        options = []
        for b in (0,1):
            if maxcost < C and j == i and b != tau:
                continue
            s = next(mask for mask in S[j][b] if maxcost >= C or i == j or mask>>i&1 == tau)
            if maxcost >= C and b == 1:
                s = full ^ S[j][0][0]
            options.append((costs[s]-(1-2*b)*w[j],b))
        threshold,b = min(options)
        assert threshold <= v
        assert cap(j,b,False) <= v <= cap(j,b,True)
        t = r-b*d
        assert 0 < t < W-d and U[j][t] == inf
        U[j][t] = v-b*w[j]
        # All unchanged finite values are exact subset minima, hence feasible
        # in their own fractional slices. The only changed entries were infinity.
    for j,(d,c) in enumerate(zip(D,w)):
        row = U[j]
        assert row[0] == 0 and row[-1] == sum(w)-c
        for t,z in enumerate(Z):
            a = row[t] if t <= W-d else inf
            b = row[t-d] if t >= d else inf
            b = b+c if b != inf else inf
            opts = (z,a,b)
            assert opts.count(min(opts)) >= 2, (j,t,opts)
    assert Z[0] == 0 and Z[-1] == sum(w)
    return v


if __name__ == '__main__':
    print("r =",r,"target count",T.count(r),"upper counts",[len(p[0]) for p in S])
    rng = Random(194)
    trials = [[0]*n,D,[-d for d in D],[1]*n,[-1]*n,list(range(n))]
    trials.extend([[rng.randint(-200,200) for _ in D] for _ in range(12)])
    trials.extend([[Q(rng.randint(-100,100),rng.randint(1,11)) for _ in D] for _ in range(4)])
    for w in trials:
        check(w)
    k = 0
    for B in (2,10*W+1):
        for j in range(6):
            order = list(range(n))
            if j:
                rng.shuffle(order)
            w = [B**i * (-1 if j and rng.randrange(2) else 1) for i in order]
            v = check(w)
            assert check(w,True) == v//1
            if not j:
                print("base",B,"raw",v,"integer",v//1)
            k += 2
    print(len(trials)+k,"tables;",n*(W+1),"rows per table")

