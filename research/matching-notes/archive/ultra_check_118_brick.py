"""Try small two-cycle graphs directly. Use bitsets of edge IDs and vertex cuts."""
from itertools import permutations
from collections import Counter
import odd_permutation as op

def check(A,B,stats):
    d=len(A)
    n=2*d
    E=[(v,d+v) for v in A]+[(v,A[j-1]) for j,v in enumerate(A)]+[(d+v,d+B[j-1]) for j,v in enumerate(B)]
    adj=[0]*n
    ids=[0]*n
    for i,(x,y) in enumerate(E):
        assert not adj[x]>>y&1 and x!=y
        adj[x]|=1<<y
        adj[y]|=1<<x
        ids[x]|=1<<i
        ids[y]|=1<<i
    assert all(mask.bit_count()==3 for mask in adj)
    common=any((v-B[j-1])%d in (1,d-1) for j,v in enumerate(B))
    assert common==any((a&b).bit_count()>=2 for j,a in enumerate(adj) for b in adj[:j])
    stats['orders']+=1
    if not common:
        stats['no common']+=1
    elif d>7:
        return
    stats['fully tested']+=1
    def solve(mask,used):
        if not mask:
            yield used
            return
        p=mask&-mask
        i=p.bit_length()-1
        options=adj[i]&mask
        while options:
            q=options&-options
            j=q.bit_length()-1
            yield from solve(mask^p^q,used|(ids[i]&ids[j]))
            options^=q
    allM=list(solve((1<<n)-1,0))
    stats['matchings']+=len(allM)
    star=(1<<d)-1
    by_spokes={M&star:M for M in allM}
    assert len(by_spokes)==len(allM)
    assert star in allM and 0 not in by_spokes
    cheap=[by_spokes[1<<i] for i in A]
    for i in range(len(E)):
        assert sum((M>>i)&1 for M in cheap)==(1 if i<d else (d-1)//2)
    for kept in range(1<<d):
        removed={x for x in A if not kept>>x&1}
        valid=op.within(A,removed) is not None and op.within(B,removed) is not None
        assert valid==(kept in by_spokes)
    # The all-spoke perfect matching permits only cuts that split a single spoke.
    # Pin its upper endpoint on the chosen shore, generating each cut once.
    for i in A:
        possible=[ids[i]]
        for j in A:
            if j!=i:
                both=ids[j]^ids[d+j]
                possible+=[p^both for p in possible]
        stats['one-spoke cuts']+=len(possible)
        for mask in possible:
            if all((M&mask).bit_count()==1 for M in cheap):
                assert mask in (ids[i],ids[d+i])
                stats['tight']+=1

for d in [5,7,9]:
    stats=Counter()
    A=tuple(range(d))
    for tail in permutations(A[1:]):
        if tail[0]<tail[-1]:
            check(A,(0,)+tail,stats)
    print(d,dict(stats))

