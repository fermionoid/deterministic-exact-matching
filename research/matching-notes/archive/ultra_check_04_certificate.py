"""Check the obstruction directly without constructing U or doing binary elimination.
Only graph data are imported. Run with python3 -B and assertions enabled.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from ultra_check_04_verify import E0
from ultra_check_04_strong import G48

X0 = 556140841
Y0 = 1023
S0 = 77594625
SWITCH = [(0,1,2,3),(0,4,5,6),(1,4,7,8),(2,5,7,9),(3,6,8,9)]
C = [2,3,4,5,19,18,12,13,8,9,14,15]
D = [[-11,-18,-1,-34,-18,-36],
     [-26,-11, 6,-28,-11,-29],
     [-35,-40,-12,-46,-19,-38],
     [-14,-6, 1,-16, 2,-17],
     [-30,-23,-15,-49,-14,-33],
     [-8,-15, 2,-31,-15,-14]]


def mask(a):
    return sum(1 << i for i in a)


def certify(binary=False):
    edges = []
    nodes = 20
    paths = []
    for i, (a,b,c) in enumerate(E0):
        start = len(edges)
        if binary:
            w = G48[i]
            extra = 2 * (w-1 if w>0 else -w)
            for k in range(1, extra+2):
                v = nodes if k<=extra else b
                if k<=extra:
                    nodes += 1
                edges.append((a,v,int(w!=0 and k%2==int(w>0))))
                a = v
        else:
            edges.append((a,b,c))
        paths.append(list(range(start,len(edges))))

    def lift(m):
        return mask(j for i,path in enumerate(paths)
                    for k,j in enumerate(path) if k%2 != ((m>>i)&1))

    X,Y = lift(X0),lift(Y0)
    S = mask(i for i,(_,_,c) in enumerate(edges) if c) if binary else S0
    T = 12 if binary else 0
    all_v = (1 << nodes)-1
    order = list(range(20,nodes))+list(range(20))
    adj = [[] for i in range(nodes)]
    lookup = {}
    for i,(a,b,c) in enumerate(edges):
        assert a!=b and (a,b) not in lookup
        lookup[a,b]=lookup[b,a]=i
        adj[a].append((b,i,c))
        adj[b].append((a,i,c))
    reached = {0}
    for _ in range(nodes):
        reached |= {v for u in reached for v,_,_ in adj[u]}
    assert len(reached)==nodes and [len(v) for v in adj]==[3]*20+[2]*(nodes-20)

    # Partition the completions by the edge covering the first present vertex.
    def moves(B):
        u = next(v for v in order if B & (1<<v))
        for v,i,c in adj[u]:
            if B & (1<<v):
                yield B ^ (1<<u) ^ (1<<v), i, c

    def enumerate_all(B):
        if not B:
            yield 0,0
        else:
            for A,i,c in moves(B):
                for m,w in enumerate_all(A):
                    yield m|(1<<i), w+c

    @lru_cache(None)
    def d(B):
        if not B:
            return 0
        return min((w+c for A,i,c in moves(B) for w in [d(A)] if w is not None),
                   default=None)

    costs = dict(enumerate_all(all_v))
    assert len(costs)==24 and set(i for m in costs for i in range(len(edges)) if m>>i&1)==set(range(len(edges)))
    assert costs[X]==d(all_v)==(1 if binary else -33) and costs[Y]==T
    assert [m for m in costs if costs[m]==costs[X]]==[X]
    assert [m for m in costs if costs[m]==T]==[Y]
    assert sum(w<T for w in costs.values())==13
    assert [m for m,w in costs.items() if w<=T and bin((X^m)&S).count('1')%2]==[Y]
    print('vertices, edges, X, Y, S',nodes,len(edges),X,Y,S)
    print('PMs in (cost, mask) order',sorted((w,m) for m,w in costs.items()))
    cheaper = [lift(Y0 ^ mask(row) ^ (15 << (10+4*i))) for i,row in enumerate(SWITCH)]
    assert all(costs[m]==T-1 for m in cheaper)
    assert max(sum(((m^Y)>>i)&1 for m in cheaper) for i in range(len(edges)))<=2
    # Nine forced differences realize the full span below T, checked by subset sums.
    rows = [(16368,4,9),(246670,1,9),(3932781,2,18),(12133984,6,13),
            (50371032,3,7),(62914907,0,22),(137104993,0,6),
            (436830406,1,6),(632291385,0,4)]
    span = {0}
    for m,i,j in rows:
        pick = lift(m)
        pins = mask([paths[i][0],paths[j][0]])
        assert pick & pins == pins and costs[pick] < T
        assert all(costs[q]>costs[pick] for q in costs if q!=pick and q&pins==pins)
        span |= {z ^ X ^ pick for z in span}
    assert len(span)==512 and (X ^ Y) not in span
    assert all((X ^ m) in span for m,w in costs.items() if w<T)
    print('size of span from nine strictly forced differences',len(span))

    # Trace the unique alternating cycle from vertex 2, beginning with Y.
    cycle = [2]
    while True:
        current = cycle[-1]
        color = Y if len(cycle)%2 else X
        nxt, = [v for v,i,c in adj[current] if (color>>i)&1]
        if nxt==2:
            break
        assert nxt not in cycle
        cycle.append(nxt)
    left,right = cycle[::2],cycle[1::2]
    cuts = [(a,b,lookup[a,b]) for a in left for b in right if (a,b) in lookup and ((X^Y)>>lookup[a,b])&1]
    assert len(cuts)==len(cycle)==(28 if binary else 12)
    assert mask(i for a,b,i in cuts)==X^Y
    def minor(a,b):
        return d(all_v ^ (1<<a) ^ (1<<b))
    if not binary:
        assert cycle==C and [[minor(a,b) for b in right] for a in left]==D
    gaps=Counter()
    for (a,b,i),(u,v,j) in combinations(cuts,2):
        gap=costs[X]+T-edges[i][2]-edges[j][2]-minor(a,v)-minor(u,b)
        assert gap>0
        gaps[gap]+=1
    print('cycle',cycle,'strict gap counts',sorted(gaps.items()))
    assert gaps==({1:25,2:27,3:40,5:164,6:53,7:69} if binary else
                  {1:5,2:3,3:4,11:13,12:7,13:5,14:9,15:11,16:9})

if __name__=='__main__':
    certify()
    certify(True)
