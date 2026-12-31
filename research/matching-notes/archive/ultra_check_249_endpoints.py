"""Exhaustive tests of the deletion query and the loop-removal rule.
X positions are consecutive even/odd pairs. Non-X parallel copies may
be present. A physical edge is represented by its index.
"""
from functools import lru_cache
from itertools import combinations, product
from random import Random
from collections import Counter
from math import inf


def check(n, extra, bans):
    E = [(2*i,2*i+1) for i in range(n)] + extra
    adj = [[] for _ in range(2*n)]
    for k,(a,b) in enumerate(E):
        adj[a].append((b,k))
        adj[b].append((a,k))

    @lru_cache(None)
    def pm(mask):
        if not mask:
            return 0,()
        a = (mask & -mask).bit_length()-1
        best = (inf,())
        for b,k in adj[a]:
            if mask>>b & 1:
                cost, sub = pm(mask^(1<<a)^(1<<b))
                best = min(best,(cost+(k>=n), sub+(k,)))
        return best

    hist = Counter()
    for ban in bans:
        left = [u for u in range(2*n) if not (ban>>(u//2) & 1)]
        allmask = sum(1<<v for v in left)
        for u in left:
            dist = [inf]*(2*n)
            def walk(i,seen,d):
                dist[i] = min(dist[i],d)
                for v,k in adj[i]:
                    if k>=n and not (seen>>(v//2) & 1):
                        walk(v^1, seen | 1<<(v//2),d+1)
            walk(u,ban | 1<<(u//2),0)
            for z in left:
                if u//2 == z//2:
                    continue
                mask = allmask ^ (1<<(u^1)) ^ (1<<z)
                d,Q = pm(mask)
                assert d==dist[z],(E,ban,u,z,d,dist[z])
                hist[d]+=1
                if d==inf:
                    continue
                # Decode the actual minimizing matching.
                match={}
                for k in Q:
                    a,b=E[k]
                    match[a]=(b,k)
                    match[b]=(a,k)
                seen={u//2}
                i=u
                for _ in range(d):
                    v,k=match[i]
                    assert k>=n and v//2 not in seen
                    seen.add(v//2)
                    i=v^1
                assert i==z and len(seen)==d+1
    return hist


def orbits():
    # A single nontrivial alternating component of h positions, including
    # h=1 parallel substitution.  Compare both directed orbits with
    # prescribed flips at every possible K, start and sign.
    counts=Counter()
    for h in range(1,6):
        for colors in product((0,1),repeat=2*h):
            x,z=colors[:h],colors[h:]
            # Z edges connect 2*i to 2*(i+1)+1 cyclically.
            for sign in (1,-1):
                delta=sign*(sum(z)-sum(x))
                for direction in (1,-1):
                    seq=[]
                    for j in range(h):
                        i=direction*j%h
                        seq.append(sign*(z[(i-(direction<0))%h]-x[i]))
                    assert sum(seq)==delta
                    for k in range(2,2*h+4):
                        for j in range(h):
                            vals=[seq[(j+i)%h] for i in range(k)]
                            if sum(vals)<=1:  # L=1
                                continue
                            if k>=h and delta>0:
                                counts['whole']+=1
                                continue
                            rest=vals[(k//h)*h:]
                            assert 0<len(rest)<h and sum(rest)>=sum(vals)>1
                            counts['removed' if k>=h else 'proper']+=1
    return counts


if __name__=='__main__':
    edges=[e for e in combinations(range(6),2) if e[0]//2!=e[1]//2]
    tab=Counter()
    for mask in range(1<<len(edges)):
        tab.update(check(3,[e for i,e in enumerate(edges) if mask>>i&1],[0,1,2,4]))
    print('all 4096 supports',sum(tab.values()),tab)
    rng=Random(249)
    tab=Counter()
    for _ in range(300):
        n=5
        extra=[e for e in combinations(range(2*n),2) for _ in range(2)
               if rng.randrange(6)==0]
        extra.append((0,1))
        tab.update(check(n,extra,[0,1,2,4,8,16,3,5,12,24]))
    print('parallel samples',sum(tab.values()),tab)
    print('orbital tests',orbits())

