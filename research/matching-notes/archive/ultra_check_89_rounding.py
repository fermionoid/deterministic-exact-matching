"""Finite checks for the shortest-path grid argument, using integer weights.
For stress tests, widths can far exceed those needed for the bound."""
from heapq import heappop, heappush
from itertools import combinations
from random import Random

rng = Random(890090)


def shortest(adj, weights, deleted, s):
    if s in deleted:
        return {}, {}
    q = [(weights[s], s, (s,))]
    d, path = {}, {}
    while q:
        w, v, partial = heappop(q)
        if v in d:
            continue
        d[v], path[v] = w,partial
        for u in adj[v]:
            if u not in deleted and u not in d:
                heappush(q,(w+weights[u],u,partial+(u,)))
    return d,path


def check(adj, weights, requests, width):
    deleted = set()
    saved = []
    while True:
        for s,t in requests:
            d,path = shortest(adj,weights,deleted,s)
            if t in d:
                break
        else:
            break
        p = path[t]
        assert d[t]>0 and len(set(p))==len(p)
        # Boundary offsets 1/2, 3/2, ..., width-1/2. For integer d
        # the bin index at offset h+1/2 is (d-h-1)//width.
        options = []
        for h in range(width):
            bins = {v:(d[v]-h-1)//width for v in d}
            cut = {v for v in d if (d[v]-weights[v]-h-1)//width != bins[v]}
            options.append((len(cut),h,cut,bins))
        count,_,cut,bins = min(options)
        assert count*width <= sum(weights)
        if not cut:
            break  # Only possible in the coarse-width stress tests.
        assert cut.isdisjoint(deleted)
        prefix = 0
        for v in p:
            prefix += weights[v]
            assert prefix==d[v]
        for old,obs in saved:
            common_bins = [obs[v] for v in p if v in old]
            assert common_bins == sorted(common_bins,reverse=True)
        saved.append((set(p),bins))
        deleted |= cut

    triples=positive=0
    for (a,aa),(b,bb),(c,cc) in combinations(saved,3):
        shared = a & b & c
        if shared:
            triples += 1
            assert len({aa[u] for u in shared})==1 or len({bb[u] for u in shared})==1
            mass = sum(weights[v] for v in shared)
            assert mass <= width
            positive += mass>0
    value = sum(sum(weights[v] for v in a) for a,_ in saved)
    assert value <= 2*sum(weights) + triples*width
    return len(saved),triples,positive


def sample():
    n = rng.randrange(10,30)
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i!=j and rng.random() < 2/n:
                adj[i].add(j)
    weights = [rng.randrange(6) for _ in range(n)]
    width = rng.randrange(2,10)
    requests = []
    for s in range(n):
        d,_ = shortest(adj,weights,set(),s)
        requests.extend((s,t) for t in d if d[t]>=width)
    rng.shuffle(requests)
    return check(adj,weights,requests,width)


if __name__=='__main__':
    results = [sample() for _ in range(2000)]
    print("tests/paths/triples sharing a vertex/positive triple intersections",
          len(results),*[sum(col) for col in zip(*results)])

