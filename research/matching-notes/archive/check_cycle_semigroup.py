"""Exhaustive small ground sets, and tests that have to switch onto other paths."""
import random
from itertools import product
from collections import Counter

from cycle_semigroup import certify, verify, free_reroute


def truth(n, arcs, k, forbidden):
    # An unused vertex is a private zero loop. Parallel arcs have distinct options.
    opts = [[(v, 0)] for v in range(n)]
    for u, v, cost in arcs:
        if {u,v}.isdisjoint(forbidden):
            opts[u].append((v, cost))
    states = {0: {0}}
    for row in opts:
        nxt = {}
        for mask, vals in states.items():
            for v, c in row:
                if not (mask & (1<<v)):
                    nxt.setdefault(mask|(1<<v),set()).update(t+c for t in vals if t+c <= k)
        states = nxt
    return states[(1<<n)-1]


def run_one(n, arcs, k, counts, oracle=True):
    cert = certify(n, arcs, k)
    if not verify(arcs, cert):
        raise AssertionError((arcs,cert))
    T = cert.deleted
    H = set(cert.witnesses)
    if oracle and not truth(n, arcs, k, T) <= H <= truth(n, arcs, k, set()):
        raise AssertionError((arcs,cert))
    for d, table in cert.tables.items():
        occ = Counter()
        for cyc in table:
            X = [arcs[e][0] for e in cyc]
            Y = [arcs[e][1] for e in cyc]
            if not (len(set(X)) == len(cyc) and X[1:]+X[:1] == Y and sum(arcs[e][2] for e in cyc)==d):
                raise AssertionError(table)
            occ.update(X)
        if cert.scale*max(occ.values()) >= len(table):
            raise AssertionError((cert,occ))
    counts["total"] += 1
    counts["multiple"] += len(cert.tables) >= 2
    counts["sum"] += len(H) > len(cert.tables)+1
    counts["retried"] += cert.scale > 1
    counts["both"] += bool(cert.tables and T)
    return cert


def run():
    counts = Counter()
    for n in range(4):
        for edges in product((-1,0,1), repeat=n*n):
            arcs = [(i//n,i%n,c) for i,c in enumerate(edges) if c >= 0]
            run_one(n, arcs, 3, counts)
    print("exhaustive",dict(counts))
    counts = Counter()
    rng = random.Random(20261214)
    for it in range(4500):
        n = rng.randint(1,9)
        k = rng.randint(1,6)
        arcs = [(rng.randrange(n),rng.randrange(n),rng.choice((0,0,1,1,2,3,4,6,10**25))) for _ in range(rng.randint(n,4*n))]
        run_one(n, arcs, k, counts)
    print("random",dict(counts))

    arcs = [(0,1,1),(2,3,1),(1,4,0),(4,0,0),(3,4,0),(4,2,0),(1,2,0),(3,0,0)]
    sol = free_reroute(5, arcs, [(0,2,3),(1,4,5)])
    if sol is None or len(set(sol)&{6,7}) < 1:
        raise AssertionError(sol)
    print("relink", sol)
    arcs = [(v,v,d) for d in (3,4) for v in range(10)]+[(10,10,2)]
    result = run_one(11, arcs, 10, counts)
    print("mixed",result.scale, result.deleted, sorted(result.tables), result.witnesses)
    if set(result.tables)!={3,4} or result.deleted!={10} or 10 not in result.witnesses:
        raise AssertionError(result)
    arcs = [(v,v,1) for v in range(4)]
    cert = run_one(4, arcs, 5, counts)
    print("fallback",cert.scale,cert.deleted)
    if cert.scale != 2 or len(cert.witnesses)!=1:
        raise AssertionError(cert)
    for n in [0,3,35,80]:
        e = [(i,(i+1)%n,int(i==0)) for i in range(n)]
        cc = run_one(n,e,6,counts,n<15)
        if n and not (1 <= len(cc.deleted) <= 8):
            raise AssertionError(cc)
    from cycle_semigroup import Certificate
    if verify([(1,1,1)],Certificate(1,1,1,{},set(),{0:()})):
        raise AssertionError("out-of-range point")
    if verify([],Certificate(1,1,1,{0:[],2:[]},set(),{0:()})):
        raise AssertionError("invalid support")
    big = 1 << 20000
    for arcs in ([], [(big-1,big-1,1)], [(big-9+i,big-9+i,1) for i in range(9)]):
        cc = certify(big, arcs, 5)
        if not verify(arcs,cc,n=big,k=5) or verify(arcs,cc,n=big,k=4) or verify(arcs,cc,n=big-1,k=5):
            raise AssertionError("bad sparse bound")
    print("structured and binary n passed")


if __name__ == "__main__":
    run()
