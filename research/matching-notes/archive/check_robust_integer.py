"""Independent enumeration of small solutions plus larger modular restart tests."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random
from robust_integer import Instance, Obstruction, small_match


def all_pm(n,E):
    inc=[[] for _ in range(2*n)]
    for e,(u,v,c) in enumerate(E):
        inc[u].append((e,v))
        inc[v].append((e,u))
    def step(S,M):
        if not S:
            yield frozenset(M)
            return
        u=min(S)
        for e,v in inc[u]:
            if v in S:
                yield from step(S-{u,v},M+[e])
    return list(step(set(range(2*n)),[]))


def partial_test(rng,stats):
    for n in range(1,6):
        for _ in range(15):
            E=[(u,v,0) for u,v in combinations(range(2*n),2) if rng.random()<0.29]
            for d in range(2,6):
                values={i:rng.randrange(d) for i in range(len(E))}
                def sums(k,U):
                    if k==len(E):return {0}
                    a=sums(k+1,U)
                    u,v,_=E[k]
                    if not U.intersection((u,v)):
                        a.update((z+values[k])%d for z in sums(k+1,U|{u,v}))
                    return a
                ok=sums(0,set())
                for t in range(d):
                    r=small_match(E,values,t,d)
                    assert (r is not None)==(t in ok)
                    if r is not None:
                        assert len(r)<d and len({v for i in r for v in E[i][:2]})==2*len(r)
                        assert sum(values[i] for i in r)%d==t
                    stats['short matching']+=1
    # Disjoint independent unit weights. Also forces the highest DP grade.
    for d in range(3,7):
        E=[(2*i,2*i+1,0) for i in range(d-1)]
        assert len(small_match(E,{i:1 for i in range(d-1)},d-1,d))==d-1
        stats['short matching']+=1


def brute_path(G,u,z,blocked):
    def visit(x,S):
        if x==z:return 0
        return min([len(G.V)+1]+[1+visit(y,S|{G.pos[y]})
                     for e in G.inc[x] for y in [G.head(x,e)]
                     if G.pos[y] not in S])
    return visit(u,blocked|{G.pos[u]})


def small_tests(rng,stats):
    for n in range(1,8):
        for _ in range(40):
            E=[(i,j,rng.randrange(2)) for i,j in combinations(range(2*n),2) if rng.random()<0.34]
            if rng.randrange(4):
                E.extend((2*i,2*i+1,rng.randrange(2)) for i in range(n))
            G=Instance(n,E)
            pm=all_pm(n,E)
            feasible={G.weight(X) for X in pm}
            for r in range(-1,n+2):
                L=rng.randint(1,3)
                status,result=G.solve(r,L,L+rng.randint(1,4))
                stats[status]+=1
                if status=='YES':
                    assert result in pm and G.weight(result)==r
                if status=='NO':assert r not in feasible
            if n==1 or not pm:continue
            G.ref(rng.choice(pm))
            for _ in range(4):
                u,v=rng.sample(range(2*n),2)
                if G.pos[u]==G.pos[v]:continue
                D={e for e in G.X if e not in (G.pos[u],G.pos[v]) and rng.random()<0.25}
                best=brute_path(G,u,v,D)
                try:
                    path=G.path(u,v,D)
                    assert len(path)==best<=G.L
                    assert not G.sites(path).intersection(D)
                    assert G.pos[v] not in G.sites(path)
                except Obstruction:
                    assert best>G.L
                stats['path comparison']+=1
            if n<3:continue
            for d in (2,3,4,5):
                try:
                    walk,data=G.phase(set(),d)
                except Obstruction:
                    stats['phase outside hypothesis']+=1
                    continue
                if walk is not None:
                    new=G.flip([walk])
                    assert len(walk)<=2*G.L+1 and new in pm
                    assert (G.weight(new)-G.weight(G.X))%d
                    stats['phase move']+=1
                else:
                    F,p,c=data
                    assert all((w-p[u]-p[v]-c)%d==0
                               for u,v,w in E if u not in F and v not in F)
                    stats['phase certificate']+=1


def restarts(stats):
    # In an even balanced complete graph the color "same shore" has even weight.
    # Toggling a single edge gives an odd solution through that edge.
    for n in (100,104):
        for change in (None,(0,n),(n-2,n-1),(n//2,n*3//2)):
            E=[(i,j,int(((i<n)==(j<n))!=((i,j)==change))) for i,j in combinations(range(2*n),2)]
            G=Instance(n,E)
            r=n//2+1
            status,M=G.solve(r,1,3)
            assert status==('NO' if change is None else 'YES'),(status,G.trace)
            if status=='YES':
                assert G.verify(M) and G.weight(M)==r
                assert any(E[e][:2]==change for e in M)
            stats['phase call']+=G.stats['phase_queries']
            stats['actual restarts']+=len(G.trace)-1
            stats['decided after residue']+=G.stats['residue_queries']
            stats['forced edges']+=G.stats['forced']
    assert stats['actual restarts']>0


if __name__=='__main__':
    rng=Random(81731)
    s=Counter()
    small_tests(rng,s)
    partial_test(rng,s)
    restarts(s)
    print(dict(s))
