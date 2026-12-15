"""Counterexample to a single price per optional closed shore.

Weights with a common target can be found without storing all search paths.
All vertices of a cell have numerical names (j,u). The final weighted graph
is simple and bicritical. An optional odd-path expansion makes it red/blue.
"""
from collections import defaultdict
from itertools import product


def parameters(k, radix=None):
    if radix is None:
        radix = 1 << (k-1).bit_length()
    if k < 1 or radix < 2 or radix & (radix-1):
        raise ValueError("positive dimension, power-of-two radix >= 2 required")
    q = radix**k
    depth = q.bit_length()-1
    B = (radix-1)*depth*k+1
    return radix, q, depth, B


def menu(k, radix=None):
    radix, q, depth, B = parameters(k, radix)
    def digit_cost(x):
        return sum((x // radix**j % radix)*B**j for j in range(k))
    return {(i,j): B**(k+i)-digit_cost(j)
            for i in range(k) for j in range(1,q)}


def path(q, secret):
    lo, hi = 0, q
    while lo+1 != hi:
        mid = (lo+hi)//2
        yield mid, secret >= mid
        if secret >= mid:
            lo = mid
        else:
            hi = mid


def query(secret, radix=None):
    k = len(secret)
    _, q, _, _ = parameters(k, radix)
    return {(i,j): int(bit) for i,u in enumerate(secret) for j,bit in path(q,u)}


def target_counts(k, radix=None):
    weights = menu(k,radix)
    _, q, _, _ = parameters(k, radix)
    ways = {0:1}
    for i in range(k):
        local = [sum(weights[i,j] for j,b in path(q,x) if b) for x in range(q)]
        after = defaultdict(int)
        for t, z in ways.items():
            for d in local:
                after[t+d] += z
        ways = after
    return dict(ways)


def graph(weights, binary=False):
    # 0..3 lie in the global clique; 4,5 are singleton odd columns.
    # 6..9 are a K4. Only 6,7,8 have exterior edges. Edge 67 costs w.
    from itertools import combinations
    E, clique = [], []
    n = 10*len(weights)
    for i, w in enumerate(weights.values()):
        t = 10*i
        P = list(range(t,t+4))
        clique += P
        E.extend((p,v,0) for p in P for v in range(t+4,t+9))
        for u,v in combinations(range(t+6,t+10),2):
            if (u,v)!=(t+6,t+7):
                E.append((u,v,0))
            elif not binary:
                E.append((u,v,w))
            else:
                chain = [u]+list(range(n,n+2*w-2))+[v]
                E.extend((a,b,1-j%2) for j,(a,b) in enumerate(zip(chain,chain[1:])))
                n += 2*w-2
    E.extend((a,b,0) for a,b in combinations(clique,2))
    return n,E


def realize(weights, choices, binary=False):
    # One fixed exterior per path. When closed, 2 and 3 pair in the clique.
    # When open, 2 joins 6, and 3 joins 7. Any unused arm is open.
    M = []
    n = 10*len(weights)
    for i,(label,w) in enumerate(weights.items()):
        t = 10*i
        M.extend([(t,t+4),(t+1,t+5)])
        if label in choices:
            M.append((t+2,t+3))
            if not choices[label]:
                M.extend([(t+6,t+8),(t+7,t+9)])
            else:
                M.append((t+8,t+9))
        else:
            M.extend([(t+2,t+6),(t+3,t+7),(t+8,t+9)])
        if binary:
            chain = [t+6]+list(range(n,n+2*w-2))+[t+7]
            M.extend(zip(chain[1-choices.get(label,0)::2],chain[2-choices.get(label,0)::2]))
            n += 2*w-2
        elif choices.get(label,0):
            M.append((t+6,t+7))
    return M


def verify():
    from collections import Counter
    from verify_port_peel import oracle, barriers
    for k, radix in ((1,4),(2,2),(2,4),(3,2),(4,2)):
        weights = menu(k,radix)
        b,q,depth,B = parameters(k,radix)
        seen = Counter()
        # For any fixed row selection, following those answers in each
        # search tree reconstructs a unique secret. Check all single trees.
        routes = [dict(path(q,x)) for x in range(q)]
        for x,a in enumerate(routes):
            assert len(a)==depth
            for z in range(x):
                c = routes[z]
                assert any(j in c and c[j]!=a[j] for j in a)
        n = 0
        for secret in product(range(q),repeat=k):
            S = query(secret,radix)
            t = sum(weights[e]*bit for e,bit in S.items())
            seen[t] += 1
            # Verify the separating linear form exactly.
            for (i,j),bit in S.items():
                assert (2*secret[i]+1-2*j>0)==bool(bit)
            if k*depth <= 10:
                assert sum(1 for bits in product((0,1),repeat=len(S))
                           if sum(x*weights[e] for x,e in zip(bits,S))==t)==1
            n += 1
        assert n == q**k and seen==target_counts(k,radix)
        t = max(seen,key=seen.get)
        print(k,radix,"cells",len(weights),"paths",n,"cost",sum(weights.values()),
              "shared",t,seen[t],flush=True)
        if k*depth<=4:
            for binary in (False,True):
                size, E = graph(weights,binary)
                costs = {(u,v):w for u,v,w in E}
                for secret in product(range(q),repeat=k):
                    S = query(secret,radix)
                    M = realize(weights,S,binary)
                    assert sorted(u for e in M for u in e)==list(range(size))
                    assert sum(costs[e] for e in M)==sum(weights[e]*bit for e,bit in S.items())
    from itertools import combinations
    for sample in ([3],[2,4]):
        size,E=graph(dict(enumerate(sample)))
        V=frozenset(range(size))
        test=oracle(V,E)
        assert all(test(V-{u,v}) for u,v in combinations(V,2))
        assert set(test(V))=={sum(v*b for v,b in zip(sample,bits))
                              for bits in product((0,1),repeat=len(sample))}
        U=frozenset(v for v in V if v%10<6)
        assert not barriers(U,[(u,v,w) for u,v,w in E if u in U and v in U])
    print("selector and graph tests passed")


if __name__=="__main__":
    verify()
