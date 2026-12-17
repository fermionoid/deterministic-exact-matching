"""Local obstruction check. B=I+A+A^T. No hypothesis on the origin of A."""
from collections import Counter
from itertools import product

def parity(x):
    return x.bit_count() & 1

def score(A, sigma, u, v):
    # B computed from A and A^T, whose diagonal in A has moved into sigma.
    z = 0
    for i, row in enumerate(A):
        if v >> i & 1:
            col = sum(((x >> i) & 1) << j for j, x in enumerate(A))
            exponent = (sigma >> i) ^ parity(row & v) ^ parity((row ^ col ^ (1 << i)) & u)
            z += 1 - 2*(exponent & 1)
    return z

def distances(A, sigma, limit):
    n = 1 << len(A)
    weights = [[score(A, sigma, u, u ^ v) for v in range(n)] for u in range(n)]
    # Closed walks which start at 0. All reachable partial costs are kept.
    states = [{0}] + [set() for i in range(n-1)]
    seen = {}
    for d in range(1,limit+1):
        states = [{w+weights[u][v] for u in range(n) for w in states[u]} for v in range(n)]
        for value in states[0]:
            assert value % 4 == 0
            if value != 0:
                seen.setdefault(value, d)
    return (seen.get(-4,0), seen.get(4,0))

def local_test(A, sigma):
    # "good" means an integrable local model, "bad" means a witness.
    nodes = range(len(A))
    def a(i,j):
        return (A[i] >> j) & 1
    def b(i,j):
        return (i == j) ^ a(i,j) ^ a(j,i)
    for i,j in product(nodes, repeat=2):
        if b(i,j) and ((sigma >> i) ^ (sigma >> j)) & 1:
            return 'unit signs'
        if not b(i,j) and a(i,j):
            return 'edge across classes'
    for i,j,k in product(nodes, repeat=3):
        if b(i,j) and b(j,k):
            if not b(i,k):
                return 'open wedge'
            if a(i,j) and a(j,k) and a(k,i):
                return 'triangle'
    return 'good'

def local(m):
    hist = Counter()
    examples = {}
    for code in range(1<<(m*m)):
        raw = [(code >> (m*i)) & ((1<<m) - 1) for i in range(m)]
        sigma = sum(x & (1<<i) for i,x in enumerate(raw))
        A = [x & ~(1<<i) for i,x in enumerate(raw)]
        kind = local_test(A,sigma)
        dist = distances(A,sigma,6)
        if kind == 'good':
            assert dist == (0,0)
        else:
            assert min(dist) > 0
        hist[kind, max(dist)] += 1
        examples[kind, max(dist)] = (A, sigma, dist)
    print('order', m, sorted(hist.items()))
    print('worst', max(examples.items(),key=lambda item: item[0][1]))

if __name__ == '__main__':
    for m in range(1,4):
        local(m)

def table_check():
    table = [
        ((2,0),2,(1,3,2),(2,1,3)),
        ((2,1),2,(1,3,2),(2,3,1)),
        ((2,1),0,(1,2,3),(3,1,2)),
        ((2,4,1),0,(1,7,6),(7,1,6)),
        ((2,4,0),0,(1,7,6),(3,7,4)),
        ((2,0,2),0,(5,3,6),(1,6,7)),
        ((0,5,0),0,(1,6,7),(3,6,5)),
    ]
    for A, signs, positive, negative in table:
        for walk, val in ((positive,4), (negative,-4)):
            u = total = 0
            for v in walk:
                total += score(A, signs, u, v)
                u ^= v
            assert (u,total) == (0,val)
    assert distances([10,12,9,0],0,3) == (3,3)
    print('7 obstruction tables and tight 4-vertex block verified')

if __name__ == '__main__':
    table_check()
