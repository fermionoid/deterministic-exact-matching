"""A search using small vertex sets and interpolation between ordinary optima.

Research draft · Awaiting independent review. See robust.md.
The proof gives polynomial time on the indicated classes, with large constants.
A smaller explicit --cap can return unknown. No randomized operations.
"""

from collections import Counter
from dataclasses import asdict, dataclass
from itertools import combinations

import networkx as nx

from general_search import allowed_parts, local_totals, perfect, union_totals, witness


@dataclass(frozen=True)
class Bound:
    vertices: int
    reason: str
    defect: int | None = None
    radius: int | None = None


def repair_budget(r):
    if not isinstance(r, int) or r <= 0:
        raise ValueError("expected a positive integer radius")
    p = 2*r+1
    pairs = max(p*p*(p-1), 4*p*p-p)
    return 2*pairs, 2*pairs+4*r+4


def underlying(n, E):
    if type(n) is not int or n < 0:
        raise ValueError("invalid order")
    H = nx.Graph()
    H.add_nodes_from(range(n))
    for u,v,w in E:
        if (not all(type(i) is int for i in (u,v,w)) or
                not (0 <= u < n and 0 <= v < n and u != v and w in (0,1))):
            raise ValueError("invalid edge")
        H.add_edge(u,v)
    return H


def spectral_test(H, k):
    """Test (3) on the uncolored simple graph, with integer matrix products."""
    if type(k) is not int or k < 1:
        raise ValueError("expected k >= 1")
    n = len(H)
    if not n:
        return False
    degree = min(dict(H.degree()).values())
    mass = 2*H.number_of_edges()
    _, F = repair_budget(2*k+1)
    if degree < 4*(F+2)+128*(4*n-1).bit_length()+64*(k+1) or mass>2*n*degree:
        return False
    sq = scaled_trace(H,k)
    return 128**(8*k)*n**4*sq <= (degree*n*n)**(8*k)


def scaled_trace(H,k):
    """Trace of the (8k)-th power of the integer centered matrix."""
    n = len(H)
    mass = 2*H.number_of_edges()
    # M = n^2 (A - b J/n). Use exact arithmetic, without floating-point norms.
    nodes = sorted(H)
    M = [[n*n*int(H.has_edge(i,j))-mass for j in nodes] for i in nodes]

    def product(A,B):
        cols = list(zip(*B))
        return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in A]

    q = 4*k
    power = q
    B = None
    while power:
        if power % 2:
            B = M if B is None else product(B,M)
        power //= 2
        if power:
            M = product(M,M)
    return sum(x*x for row in B for x in row)


def degree_sum(H, left=None):
    """Minimum over missing pairs, returning None for an empty test family."""
    if left is None:
        pairs = combinations(H,2)
    else:
        right = set(H)-left
        pairs = ((i,j) for i in left for j in right)
    return min((H.degree(i)+H.degree(j) for i,j in pairs if not H.has_edge(i,j)),
               default=None)


def bounds(H, k=None):
    """Return an unconditional sufficient budget for this graph.

    Any two-coloring of each bipartite component works when the graph has
    a perfect matching. Components with unequal shores have none.
    """
    n = len(H)
    best = Bound(n,"all vertices")
    if not n or n%2:
        return Bound(0,"empty or odd")
    tests = [(n,degree_sum(H),"general")]
    if nx.is_bipartite(H):
        color = nx.bipartite.color(H)
        L = {i for i,w in color.items() if w==0}
        if len(L)*2 != n:
            return Bound(0,"unbalanced")
        tests.append((len(L),degree_sum(H,L),"bipartite"))
    for base, lowest, tag in tests:
        defect = 0 if lowest is None else max(0,base-lowest)
        bound = 160*(1280+defect)
        if bound < best.vertices or best.reason=="all vertices":
            best = Bound(min(n,bound),tag+" degree sum",defect)
        for r in (1,2):
            cost, deleted = repair_budget(r)
            if lowest is None or (r==2 and lowest>=base+deleted):
                if cost < best.vertices or best.vertices==n:
                    best = Bound(min(n,cost),tag+" short repairs",defect,r)
                break
    if k is not None and spectral_test(H,k):
        r = 2*k+1
        if repair_budget(r)[0] < best.vertices:
            best = Bound(repair_budget(r)[0],"trace test",radius=r)
    return best


def cycle_parts(E,M,N):
    """Yield the successive old and new edges in each alternating cycle."""
    old = {u:i for i in M for u in E[i][:2]}
    new = {u:i for i in N for u in E[i][:2]}
    left = set(M)-set(N)
    while left:
        v0 = E[min(left)][0]
        old_list, new_list = [], []
        v = v0
        while True:
            i = old[v]
            left.remove(i)
            old_list.append(i)
            x,y,_ = E[i]
            v = x+y-v
            j = new[v]
            new_list.append(j)
            x,y,_ = E[j]
            v = x+y-v
            if v==v0:
                break
        yield old_list, new_list


def complete_near(V,E,ids,partial):
    """A perfect completion with the fewest additions, retaining edge IDs."""
    exposed = V-{u for i in partial for u in E[i][:2]}
    if len(exposed)!=2 or len(partial)*2+2!=len(V):
        raise AssertionError("invalid intermediate matching")
    for i in ids:
        u,v,_ = E[i]
        if u in exposed and v in exposed:
            return tuple(sorted(partial | {i}))
    # A minimum-cost perfect matching with cost 0 on retained edges and 1 elsewhere.
    change = [(u,v,int(i not in partial)) for i,(u,v,_) in enumerate(E)]
    result = perfect(V,change,ids)
    if result is None:
        raise AssertionError("the interpolation started with a perfect matching")
    return result


def interpolation(V,E,ids,stats=None):
    """Generate actual witnesses. The list always includes both endpoints."""
    ids = tuple(ids)
    lo = perfect(V,E,ids)
    if lo is None:
        return {}
    hi = perfect(V,E,ids,-1)
    out = {witness(V,E,lo):lo}
    top = witness(V,E,hi)
    out.setdefault(top,hi)
    if stats is None:
        stats = Counter()
    if max(out)-min(out) <= 1:
        return out
    base = set(lo)
    for old,new in cycle_parts(E,lo,hi):
        partial = base-{old[0]}
        for j in range(1,len(new)):
            partial.remove(old[j])
            partial.add(new[j-1])
            completed = complete_near(V,E,ids,partial)
            out.setdefault(witness(V,E,completed),completed)
            stats["repairs"] += 1
            stats["largest_repair"] = max(stats["largest_repair"],len(set(completed)-partial))
        base = partial | {new[-1]}
        out.setdefault(witness(V,E,base),tuple(sorted(base)))
    if base != set(hi):
        raise AssertionError("alternating cycles failed to reconstruct the optimum")
    return out


def trial(n,E,W,stats=None):
    """One trial. W is unrestricted internally, and no edge leaves W."""
    if stats is None:
        stats = Counter()
    W = set(W)
    V = set(range(n))-W
    ids = tuple(range(len(E)))
    out = local_totals(W,E,ids)
    if not out:
        return {}
    parts = allowed_parts(V,E,ids)
    if parts is None:
        return {}
    for U,I in parts:
        table = interpolation(U,E,I,stats)
        stats["pieces"] += 1
        out = union_totals(out,table)
    return out


def all_totals(n, edges, *, cap=None, k=None, target=None):
    """Return witnesses, whether the requested answer is settled, and diagnostics.

    With target=None this asks for the entire spectrum. With target set,
    an early stop may leave the rest of the spectrum incomplete.
    """
    E = list(edges)
    H = underlying(n,E)
    if cap is not None and (type(cap) is not int or cap < 0):
        raise ValueError("cap must be nonnegative")
    rule = bounds(H,k)
    limit = rule.vertices if cap is None else min(cap,rule.vertices)
    stats = Counter()
    data = {"bound":asdict(rule),"used_cap":limit,"stats":stats}
    V = set(range(n))
    ids = range(len(E))
    out = interpolation(V,E,ids,stats)
    if not out:
        return {},True,data
    low,high = min(out),max(out)

    def complete():
        if target is not None:
            return target in out or target < low or target > high
        return len(out)==high-low+1

    if complete():
        return out,True,data
    if limit >= n:
        # The full-set trial alone is then sufficient.
        stats["full_table"] += 1
        return local_totals(V,E,ids),True,data
    for m in range(0,limit+1,2):
        for W in combinations(range(n),m):
            stats["trials"] += 1
            out.update(trial(n,E,W,stats))
            if complete():
                return out,True,data
    return out,limit//2>=rule.vertices//2,data


def solve(instance, *, cap=None, k=None):
    n,r,E = instance["n"],instance["r"],instance["edges"]
    if type(r) is not int:
        raise ValueError("r must be an integer")
    totals,done,info = all_totals(n,E,cap=cap,k=k,target=r)
    if r in totals:
        matching = totals[r]
        if witness(set(range(n)),E,matching)!=r:
            raise AssertionError("incorrect answer")
        return dict(status="yes",matching=matching,**info)
    return dict(status="no" if done else "unknown",**info)


if __name__ == "__main__":
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", help="repository-format JSON instance")
    parser.add_argument("--cap", type=int, help="maximum size of W, in vertices")
    parser.add_argument("--spectral", type=int, help="try the trace certificate at this k")
    opt = parser.parse_args()
    with open(opt.file,encoding="utf8") as stream:
        print(json.dumps(solve(json.load(stream),cap=opt.cap,k=opt.spectral),sort_keys=True))
