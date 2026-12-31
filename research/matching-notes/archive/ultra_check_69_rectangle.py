"""Exhaust both rectangle types modulo flips constant along either row block.
For each row i of A, x_i is C[i,B]; y_i is C[B,i].  Set the first bit
of all x_i to zero, and y_0 to zero.  Every 2+2 test is unchanged.
"""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter


def quad(x,u,y,v,b,diff):
    for j,k in combinations(range(b),2):
        bits=[(x>>j ^ x>>k)&1,(u>>j ^ u>>k)&1,
              diff^((y>>j ^ v>>j)&1),diff^((y>>k ^ v>>k)&1)]
        if sum(bits)==2:
            return False
    return True


def test(b,diff):
    m=1<<b
    table={}
    for x in range(0,m,2):
        for u in range(0,m,2):
            table[x,u]=[z for z in range(m) if quad(x,u,z,0,b,diff)]
    def follow(item):
        x,y=item
        return {(u,y^z) for u in range(0,m,2) for z in table[x,u]}
    @lru_cache(None)
    def adj(item):
        return follow(item)
    counts=Counter()
    # Repeating a state is permitted, provided it passes its own test.
    for x in range(0,m,2):
        a=(x,0)
        for c in adj(a):
            counts[2]+=1
            for e in adj(a)&adj(c):
                counts[3]+=1
                if diff==0:
                    nrows=sum(bool(k[0]) for k in [a,c,e])
                    assert nrows<=1
                    if nrows:
                        assert c[1]==e[1]==0
                    else:
                        assert (c[1]|e[1]).bit_count()<=1
                elif b>=5:
                    raise AssertionError((a,c,e))
    print(b,"different" if diff else "equal",dict(counts),flush=True)


def cycle(n):
    # Select exactly two indices per group of n points.
    # At every vertex of the cycle fix the local data of its in/out edges.
    # Check all local assignments for indegrees 0,1,2.
    vals=range(1,2**n-1)
    opts=Counter()
    for indeg in range(3):
        for labels in combinations(range(n),indeg):
            for outgoing in product(vals,repeat=2-indeg):
                assert any(set(labels)<={i,j} and all(((x>>i)^(x>>j))&1 for x in outgoing)
                           for i,j in combinations(range(n),2))
                opts[indeg]+=1
    print("local choices",n,dict(opts))


if __name__=="__main__":
    for b in (3,4,5,6,7):
        for diff in (0,1):
            test(b,diff)
    for n in (3,4,5,6,7):
        cycle(n)

    # Different-type 4 by 4 example and same-type 2 by 3 example.
    def forbidden(N,a):
        h=len(N)
        for mask in range(1,1<<h):
            if (mask>>a).bit_count()%2 or mask.bit_count()%2:
                continue
            odd=sum((N[i]&mask).bit_count()%2 for i in range(h) if mask>>i&1)
            if 2*odd==mask.bit_count():
                yield mask
    N=[0,96,160,192,238,222,190,126]
    assert not list(forbidden(N,4))
    # Equal types with two points on the first side: rows on both sides vary.
    # Two A rows point only to b1.  b1 points only to the first A position.
    assert not list(forbidden([4,4,1,0,0],2))
    # A directed cycle with one varying target row per group.
    N=[1<<6,0,0, 1,0,0, 1<<3,0,0]
    successful=[mask for mask in range(1,1<<9)
        if all(((mask>>(3*j))&7).bit_count()%2==0 for j in range(3))
        and 2*sum((x&mask).bit_count()%2 for i,x in enumerate(N) if mask>>i&1)==mask.bit_count()]
    assert successful and min(mask.bit_count() for mask in successful)==6
    print("two sharp rectangles verified; 3-block directed cycle:",len(successful),"witnesses")
