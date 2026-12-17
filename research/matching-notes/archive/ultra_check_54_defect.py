"""Independently enumerate the packing, forcing and deficiency in the directed extremal construction."""
from itertools import combinations,product
from functools import lru_cache
from collections import Counter
def sub(x):
    y=x
    while True:
        yield y
        if not y:return
        y=(y-1)&x
def low(x):
    while x:
        y=x&-x;yield y;x^=y
def check(n,arcs):
    V=(1<<n)-1
    W=(1<<(2*n))-1
    out=[0]*n;incident=[[] for _ in range(2*n)]
    for t,(i,j) in enumerate([(i,i) for i in range(n)]+arcs):
        if t>=n:out[i]|=1<<j
        a=2*i;b=2*j+1
        incident[a].append(1<<b);incident[b].append(1<<a)
    @lru_cache(None)
    def cyclic(x):
        if not x:return False
        for v in low(x):
            if not x&out[v.bit_length()-1]:return cyclic(x^v)
        return True
    @lru_cache(None)
    def perfect(x):
        if not x:return 1
        v=x&-x
        return sum(perfect(x^v^u) for u in incident[v.bit_length()-1] if x&u)
    @lru_cache(None)
    def covered(x):
        if not x:return 0
        v=x&-x
        return max([covered(x^v)]+[2+covered(x^v^u) for u in incident[v.bit_length()-1] if x&u])
    def pack(bad):
        @lru_cache(None)
        def solve(x):
            return max([0]+[1+solve(x^z) for z in sub(x) if z and bad[z]])
        return solve(V)
    def expand(x):return sum(3<<(2*(v.bit_length()-1)) for v in low(x))
    D={z:cyclic(z) for z in sub(V)}
    G={z:perfect(expand(z))>1 for z in sub(V)}
    assert G==D and pack(G)==pack(D)
    t=min(z.bit_count() for z in sub(V) if not D[V^z])
    for z in sub(V):
        if z.bit_count()!=t or D[V^z]:continue
        U=W^expand(z)
        L=U|(expand(z)&0x55555555)
        assert L.bit_count()-covered(L)==t
    return pack(G),t
if __name__=='__main__':
    for n,loops in [(3,True),(4,False)]:
        arcs=[(i,j) for i,j in product(range(n),repeat=2) if loops or i!=j]
        C=Counter(check(n,[e for i,e in enumerate(arcs) if x>>i&1]) for x in range(1<<len(arcs)))
        print(n,loops,sum(C.values()),sorted(C.items()))

