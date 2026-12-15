from itertools import combinations, product
from collections import Counter
from random import Random
from local_interval import directed_oracle, general_oracle, harvest, matching, accepts


def all_cycles(base, edges, s):
    out = [[] for _ in range(2*len(base))]
    for e, (u, v, w) in enumerate(edges):
        for a, b in ((u,v),(v,u)):
            out[a].append((b^1, w-base[a//2], e))
    def paths(src, u, visited, gain):
        for v, a, e in out[u]:
            if v == src:
                yield frozenset(visited), gain + a
            elif v//2 not in visited and len(visited)<s and v//2>src//2:
                yield from paths(src, v, visited | {v//2}, gain+a)
    for start in range(0, 2*len(base), 2):
        yield from paths(start, start, {start//2}, 0)


def test(base, edges, s, bip=True, H=None):
    H = s if H is None else H
    n = len(base)
    cycles = list(all_cycles(base, edges, s))
    asks = [general_oracle(base, edges)]
    if bip:
        arcs = [(i//2, j//2, w-base[i//2]) for i,j,w in edges]
        asks.append(directed_oracle(n, arcs))
    stats = Counter()
    for ask in asks:
        def checked(U, s, kind):
            answer = ask(U, s, kind)
            possible = { (v,t) for v,t in cycles if not v.intersection(U) and accepts(t,kind) }
            assert bool(possible) == (answer is not None)
            if answer:
                assert (frozenset(answer.sites), answer.gain) in possible
                matching(base, edges, [answer], [0])
            stats['queries'] += 1
            return answer
        R, moves, used, why, d = harvest(checked, s, H)
        stats[why] += 1
        stats['instances'] += 1
        assert 0 in R and len(used)<=2*s*H and len(moves)<=2*H
        for t, idx in R.items():
            result = matching(base, edges, moves, idx)
            assert sum(z for _,_,z in result)==sum(base)+t
            stats['witnesses'] += 1
        if why=='full':
            assert len(R)==2*H+1
        if why=='periodic':
            assert 2<=d<=s
            assert all((t in R)==(t+d in R) for t in range(-H,H-d+1))
            if H>=s*(d-1):
                A={0}
                for c in moves:
                    A|={a+c.gain for a in A}
                assert {a%d for a in A}=={t%d for t in R}
        remaining = [t for v,t in cycles if not v.intersection(used)]
        if why=='nonpositive':assert all(t<=0 for t in remaining)
        if why=='nonnegative':assert all(t>=0 for t in remaining)
        if why=='periodic':assert all(t%d==0 for t in remaining)
    return stats


if __name__=='__main__':
    counts = Counter()
    # All simple nonbase cross edges on three positions, all colors.
    for base in product((0,1),repeat=3):
        for val in product((-1,0,1),repeat=6):
            edges=[(2*i,2*j+1,v) for (i,j),v in zip(
                ((i,j) for i in range(3) for j in range(3) if i!=j),val) if v!=-1]
            counts.update(test(base, edges, 3))
    rng=Random(1712)
    for n in range(1,10):
        for _ in range(55):
            base=[rng.randrange(2) for i in range(n)]
            edges=[(i,j,rng.randrange(2)) for i,j in combinations(range(2*n),2) if rng.random()<0.23]
            if edges:
                i,j,w=rng.choice(edges)
                edges.append((i,j,1-w))
            s=rng.randint(1,min(n,5))
            counts.update(test(base,edges,s,False,rng.choice([s,s*s])))
    for vals in ([2,-2]*10,[1,-1]*4,[2,-2,3,-3]*6,[3,-3]*16,[4,-4,6,-6]*16):
        base,edges=[],[]
        for t in vals:
            u=len(base)
            for i in range(abs(t)):
                base.append(int(t<0))
                edges.append((2*(u+i), 2*(u+(i+1)%abs(t))+1, int(t>0)))
        s=max(map(abs,vals))
        counts.update(test(base,edges,s,True,s))
        counts.update(test(base,edges,s,True,s*s))
    print('Passed',dict(counts))
