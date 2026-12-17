"""Brute force cross-check on edge masks and deterministic graph families."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
from dyadic_joins import solve

def all_values(edges):
    parity = [0]
    total = [0]
    for u,v,w in edges:
        mask = (1<<u) ^ (1<<v)
        parity.extend([x ^ mask for x in parity])
        total.extend([a + w for a in total])
    val = defaultdict(set)
    for p,s in zip(parity,total):
        val[p].add(s)
    return val

def verify(n, edges, targets, moduli, stats):
    truth = all_values(edges)
    stats['graphs'] += 1
    for target in targets:
        for q in moduli:
            residues = {s%q for s in truth[target]}
            for r in range(q):
                stats['calls'] += 1
                x = solve(n, edges, target, r-2*q, q, stats)
                assert (x is not None) == (r in residues), (n,edges,target,r,q,x)
                if x is not None:
                    assert 0 <= x < 1<<len(edges)
                    vs = s = 0
                    for j,(u,v,w) in enumerate(edges):
                        if x & (1<<j):
                            vs ^= (1<<u) ^ (1<<v)
                            s += w
                    assert vs==target and s%q==r
                    stats['yes'] += 1

def main():
    ran = Random(9713)
    stats = Counter()
    for n in range(1,5):
        pairs = list(combinations(range(n),2))
        for mult in product((None,-1,0,2),repeat=len(pairs)):
            edges = [(u,v,w) for (u,v),w in zip(pairs,mult) if w is not None]
            verify(n,edges,[0,(1<<n)-1],(4,8),stats)
    print("small",stats,flush=True)
    for i in range(560):
        n = ran.randrange(1,10)
        m = ran.randrange(0,16)
        edges = [(ran.randrange(n),ran.randrange(n),ran.choice(
            (-1,0,1,2,3,1<<97,-(1<<130)+13,ran.randrange(-100,101)))) for _ in range(m)]
        parity = 0
        for u,v,w in edges:
            if ran.getrandbits(1): parity ^= (1<<u) ^ (1<<v)
        verify(n,edges,{0,parity,ran.randrange(1<<n)},(1,2,4,8,16,32),stats)
    print("mixed",stats,flush=True)
    for n in (4,5,6):
        for j in range(4):
            edges = [(u,v,2*ran.randrange(-4,5)+1) for u,v in combinations(range(n),2)]
            verify(n,edges,[0,3],(4,8,16,32),stats)
    for n in (3,4,6,7):
        # A long sequence of double edges and one closing edge.
        edges = [(i,i+1,1+2*j) for i in range(n-1) for j in range(2)]+[(n-1,0,1)]
        verify(n,edges,[0,3],(4,8,16,32,64),stats)
    print("total",stats,flush=True)
    assert all(stats[x] for x in ['high','no_parity','loop','pair','simple'])
    # Large encodings and explicit search-stack regression cases.
    q=1<<1100
    assert solve(2,[(0,1,1)],3,1,q)==1
    assert solve(2,[(0,1,1)],3,1+(q>>1),q) is None
    assert solve(1<<70,[(0,0,1)],0,1,8)==1
    assert solve(1<<70,[((1<<69),1<<69,1)],0,1,8)==1
    assert solve(1<<70,[(0,0,1)],8,1,8) is None
    entry={}
    assert solve(1,[(0,0,q>>1)],0,q>>1,q,entry)==1
    assert entry["nodes"]>=1100
    print("deep",entry,flush=True)
    # Previous high-rank enumeration would need 715,827,883 trials here.
    marks = {}
    assert solve(31,[(i,i,1) for i in range(31)],0,31,32,marks)==(1<<31)-1
    assert marks.get('high_poly')==1
    # One forced bridge, one odd loop pinned at the first level,
    # then 31 unit increments after a division by two.
    e = [(0,1,-99),(1,1,1)] + [(i,i,2) for i in range(31)]
    marks = {}
    assert solve(31,e,3,-99+63,64,marks)==(1<<len(e))-1
    assert marks['high_poly'] and marks['loop']
    print("polynomial branch",marks,flush=True)
    # This call has 210 binary variables before the vertex conditions.
    n=21
    edges = [(u,v,1) for u,v in combinations(range(n),2)]
    witness=solve(n,edges,0,13,16,stats)
    assert witness is not None
    print("K21", witness.bit_count(), "mod",16)

if __name__ == '__main__':
    main()
