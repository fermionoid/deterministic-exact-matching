"""End-to-end exact spectra and restored witness checks for §§99-100."""
from collections import Counter
from itertools import combinations,product
from random import Random
from penalty import decide,solve,module_spectrum
from verify_exposure import costs
from verify_odd_modules import rings
from verify_triangle_layers import wheel
from verify_hot_modules import forced_split, concentrated, random_case


def check(n,E,out,stats):
    truth = costs(frozenset(range(n)),E)
    assert set(out)==truth,(n,E,out,truth)
    stats['graphs'] += 1
    stats['empty'] += int(not truth)
    stats['multi'] += int(len(truth)>1)
    stats['holes'] += int(bool(truth) and max(truth)+1-min(truth)>len(truth))
    for c,M in out.items():
        assert sorted(v for i in M for v in E[i][:2])==list(range(n))
        assert sum(E[i][2] for i in M)==c
        stats['witnesses'] += 1


def integrated():
    stats,events = Counter(),Counter()
    rng = Random(100003)
    assert decide(0,[],0) and not decide(0,[],1)
    assert not decide(2**100,[],0) and not decide(0,[],2**100)
    C = [(v,(v+1)%12,v%2) for v in range(12)]
    assert [r for r in range(-1,8) if decide(12,C,r)]==[0,6]
    assert not decide(3,[(1,2,0)],0) and not decide(2,[(1,1,1)],1)
    def verify(n,E):
        record = Counter()
        out = solve(n,E,stats=record)
        check(n,E,out,stats)
        if out:
            assert record['kappa']>=max(out)
            stats['strict'] += int(record['kappa']>max(out))
            stats['using high vertices'] += int(record['high']>0)
            stats['tight deletion'] += int(record['removed']==8*record['kappa']>0)
        events.update(record)
    for n in (0,2,4):
        pairs = list(combinations(range(n),2))
        for values in product(range(3), repeat=len(pairs)):
            E = [(u,v,c-1) for (u,v),c in zip(pairs,values) if c]
            verify(n,E)
    for n in (5,6,8,10):
        for _ in range(100):
            E = [(u,v,rng.randrange(2)) for u,v in combinations(range(n),2)
                 if not rng.randrange(4)]
            if rng.randrange(3):
                E.extend((u,u+1,0) for u in range(0,n-1,2))
            if E:
                u,v,c = rng.choice(E)
                E.extend([(v,u,c),(u,v,1-c),(v,v,1)])
            rng.shuffle(E)
            verify(n,E)
    # The unique PM is blue. Dropping the endpoints earns three red edges
    # while paying two units, requiring eight deleted vertices in the kernel.
    verify(8,[(v,v+1,v%2) for v in range(7)])
    verify(12,[(v,(v+1)%12,v%2) for v in range(12)])
    for m in (3,5):
        for five in (False,True):
            verify(*wheel(m,five))
    for m,h in [(1,1),(3,1),(2,2)]:
        verify(*rings(m,h)[:2])
    assert stats['holes'] and stats['strict'] and stats['tight deletion']
    print('end to end',stats,events,flush=True)


def modules():
    stats,events = Counter(),Counter()
    rng = Random(99173)
    balanced = (frozenset(),(),frozenset())
    def verify(n,E,R,blocks):
        record = Counter()
        out = module_spectrum(E,blocks,balanced,R,record)
        check(n,E,out,stats)
        events.update(record)
    def binary(graph):
        n,E,R,B = graph
        blocks = [(frozenset(A),tuple(frozenset([t]) for t in T),frozenset())
                  for A,T in B]
        U = set(R).union(*(set(A)|set(T) for A,T in B))
        blocks.extend((frozenset([v]),(),frozenset()) for v in range(n) if v not in U)
        verify(n,E,R,blocks)
    for k in (2,3):
        for reverse in (False,True):
            binary(forced_split(k,reverse))
    for k in (1,2,3,4):
        binary(concentrated(k))
    for k,limit in [(0,40),(1,60),(2,60),(3,10)]:
        for _ in range(limit):
            binary(random_case(rng,k))
    # Two ordinary blocks, two factor-critical triangles, and two even
    # middle graphs. Row contacts may land on any of the three types.
    for k in (1,2,3):
        for _ in range(35):
            blocks = []
            E = []
            R = frozenset(range(14,14+k))
            for base in (0,7):
                a,b,x,y,z,c,d = range(base,base+7)
                O,T,Z = frozenset([a,b]),frozenset([x,y,z]),frozenset([c,d])
                blocks.append((O,(T,),Z))
                E.extend([(a,x,0),(b,y,0),(x,y,0),(y,z,0),(z,x,0),(c,d,0)])
                E.extend((u,v,rng.randrange(2)) for u,v in product(O,Z) if rng.randrange(2))
                if rng.randrange(2):
                    E.append((a,b,1))
                E.extend((u,v,0) for u,v in product(R,O|T|Z) if not rng.randrange(4))
            E.extend((u,v,0) for u,v in product((0,1),(7,8)) if rng.randrange(2))
            if k%2:
                blocks.append((frozenset([14+k]),(),frozenset()))
                E.extend((v,14+k,0) for v in (0,1,7,8))
            verify(14+k+k%2,E,R,blocks)
    assert all(events['lift '+name] for name in ('tree','pair','located','free','one'))
    print('module assembly',stats,events,flush=True)


if __name__=='__main__':
    integrated()
    modules()
