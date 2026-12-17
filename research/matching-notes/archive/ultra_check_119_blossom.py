"""Independent maximum matching comparison by vertex subsets."""
from functools import lru_cache
from itertools import combinations
from random import Random
from collections import Counter
from unweighted import maximum

stats=Counter()
def check(n,E,val=None):
    first={}
    adj=[0]*n
    for i,e in enumerate(E):
        x,y=e[:2]
        if x==y:
            continue
        first.setdefault(tuple(sorted((x,y))),i)
        adj[x]|=1<<y
        adj[y]|=1<<x
    @lru_cache(None)
    def rec(mask):
        if not mask:
            return 0
        low=mask&-mask
        other=mask^low
        best=rec(other)
        options=adj[low.bit_length()-1]&other
        while options:
            z=options&-options
            options^=z
            best=max(best,1+rec(other^z))
        return best
    M=maximum(n,iter(E))
    if val is None:
        val=rec((1<<n)-1)
    assert len(M)==val and set(M)<=set(first.values()),(n,E,M,val)
    assert len({v for i in M for v in E[i][:2]})==2*val
    stats['graphs']+=1
    stats['odd']+=n%2
    stats['nonperfect']+=2*val<n
    rec.cache_clear()

if __name__=='__main__':
    for n in range(7):
        edges=list(combinations(range(n),2))
        for code in range(1<<len(edges)):
            check(n,[e for i,e in enumerate(edges) if code>>i&1])
    print('simple',dict(stats))
    rng=Random(119)
    for n in (7,8,9,10,11,12,13,14,16):
        for _ in range(120):
            E=[(rng.randrange(n),rng.randrange(n),rng.randrange(-3,4))
               for _ in range(rng.randint(n,4*n))]
            E.extend((b,a) for a,b,c in E[:3])
            rng.shuffle(E)
            check(n,E)
    for t in (1,4,21,1100):
        root=2*t
        E=[(i,i+1) for i in range(0,root,2)]
        for i in range(0,root,2):
            a=i-1 if i else root
            E.extend([(a,i),(a,i+1)])
        check(root+1,E,t)
        check(root+2,E+[(root-1,root+1)],t+1)
        check(root+2,E+[(root-2,root+1)],t+1)
    print('all',dict(stats))

