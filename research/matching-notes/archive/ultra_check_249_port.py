"""Check the four actual circles in section 3 on small nonbipartite
multigraphs. Sweep both orientations, including parallel replacements.
"""
from itertools import combinations
from random import Random
from collections import Counter


def test(rng,n,e,kind):
    # X=consecutive pairs; underlying graph is complete minus a matching.
    N=2*n
    missing=set()
    perm=list(range(N))
    rng.shuffle(perm)
    for a,b in zip(perm[::2],perm[1::2]):
        if a^1 != b:
            missing.add(tuple(sorted((a,b))))
    edges=[(i,i+1) for i in range(0,N,2)]
    for a,b in combinations(range(N),2):
        if (a,b) not in missing:
            if a^1!=b:
                edges.append((a,b))
            if (a^1)==b or rng.randrange(8)==0:
                edges.append((a,b))
    star=rng.randrange(N)
    if kind==0:
        w=[1-int(star in edge) for edge in edges]
    elif kind==1:
        w=[int((u%2)!=(v%2)) for u,v in edges]
    else:
        w=[rng.randrange(2) for _ in edges]
    ban={1}
    root=0
    adj=[[] for _ in range(N)]
    for k,(a,b) in enumerate(edges):
        if k>=n and not ({a//2,b//2}&ban):
            for i,j in [(a,b),(b,a)]:
                adj[i].append((i,j^1,k))

    def path(i,j,forbid):
        assert i//2!=j//2 and not ({i//2,j//2}&forbid)
        for f in adj[i]:
            if f[1]==j:
                return [f]
        for f in adj[i]:
            if f[1]//2 in forbid|{i//2,j//2}:
                continue
            for g in adj[f[1]]:
                if g[1]==j:
                    return [f,g]
        raise AssertionError('no path')

    def middle(route):
        return {t[1]//2 for t in route[:-1]}

    def cost(route):
        return sum(w[k]-w[i//2] for i,j,k in route)

    def circle(route):
        assert len(route)<6
        assert all(a[1]==b[0] for a,b in zip(route,route[1:]+route[:1]))
        vertices=[x for i,j,k in route for x in edges[k]]
        assert len(vertices)==len(set(vertices))==2*len(route)
        assert set(vertices)=={x for i,j,k in route for x in [i,i^1]}
        assert cost(route)==sum(w[k] for i,j,k in route)-sum(w[i//2] for i,j,k in route)
        return cost(route)%e

    states=[i for i in range(N) if i//2 not in ban|{root//2}]
    P={i:path(root,i,set()) for i in states}
    H={i:cost(P[i])%e for i in states}
    fails=False
    cycles=0
    for i in states:
        for a in adj[i]:
            j=a[1]
            if j//2==root//2:
                continue
            if i==j:
                fails |= bool(circle([a]))
                cycles+=1
                continue
            alt=path(root,i,{j//2})
            back=path(i,root,middle(P[i])|middle(alt))
            close=path(j,root,middle(P[j])|middle(alt)|{i//2})
            check=[P[i]+back,alt+back,P[j]+close,alt+[a]+close]
            z=[circle(c) for c in check]
            cycles+=4
            if not any(z):
                assert (H[j]-H[i]-cost([a]))%e==0
            else:
                fails=True
    if not fails:
        cset={(w[i//2]-H[i]-H[i^1])%e for i in states}
        assert len(cset)==1
        c=cset.pop()
        for k,(a,b) in enumerate(edges):
            if a in H and b in H:
                assert (w[k]-H[a^1]-H[b^1]-c)%e==0
    if kind==0 or kind==1 and e==2:
        assert not fails
    return cycles,fails


if __name__=='__main__':
    rng=Random(249)
    loops=0
    counts=Counter()
    for e in (2,3,4,6,9,12):
        for kind in range(3):
            for _ in range(10):
                k,b=test(rng,8,e,kind)
                loops+=k
                counts['nonzero' if b else 'potentials']+=1
    print(loops,counts)

