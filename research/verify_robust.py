"""Independent enumeration checks and constructive tests for robust.md.

Run with assertions enabled. Small exhaustive tests check the implementation.
The direct path and switching tests exercise the mechanism without guessing a
complete matching or relying on the default vertex budget.
"""
from collections import Counter
from itertools import combinations
from random import Random

import networkx as nx

import robust_search as rs
import general_search as gs
from verify_general import enumerated, sample


def budget_check():
    for radius, parameters in [(1,(66,74)), (2,(200,212)), (3,(588,604))]:
        assert rs.repair_budget(radius) == parameters


def valid(V,E,W):
    used = [x for i in W for x in E[i][:2]]
    assert len(used)==len(V) and set(used)==set(V)
    return sum(E[j][2] for j in W)


def small(name,i):
    n,E = sample(name,i)
    V = set(range(n))
    all_matches = enumerated(V,E)
    actual = {valid(V,E,M) for M in all_matches}
    total,done,_ = rs.all_totals(n,E)
    assert done and total.keys()==actual
    for t,M in total.items():
        assert valid(V,E,M)==t
    limited,settled,info = rs.all_totals(n,E,cap=0)
    assert limited.keys()<=actual and (not settled or actual==limited.keys())
    for t,M in limited.items():
        assert valid(V,E,M)==t
    stats = Counter(totals=len(actual),base=len(limited),gapped=int(limited.keys()!=actual),
                    repairs=info["stats"]["repairs"])
    if limited.keys()!=actual and n<=10:
        current = set(limited)
        for u,v in sorted({tuple(sorted((x,y))) for x,y,_ in E}):
            new = rs.trial(n,E,{u,v})
            assert new.keys()<=actual
            for t,M in new.items():
                assert valid(V,E,M)==t
            current.update(new)
            if current==actual:
                break
        stats["pair_recovered"] += len(current)-len(limited)
    return stats


def connectors(case,seed):
    """Write one long switch as an exact integer combination of short ones."""
    rnd = Random(5084941 + seed)
    side = 10 + seed % 13
    r = 3
    n = side*2
    partner = lambda x: x^1
    vertices = range(n)
    # Row 2i and column 2i+1 are a base pair. The forward ring is present.
    E = {tuple(sorted((2*j,2*((j+1)%side)+1))) for j in range(side)}
    E.update((2*i,2*i+1) for i in range(side))
    for x,y in combinations(vertices,2):
        if case=="bip" and x%2==y%2:
            continue
        if rnd.randrange(100)<(74 if case=="bip" else 53):
            E.add((x,y))
    arcs = [[] for _ in vertices]
    for x,y in sorted(E):
        if x^1!=y:
            arcs[x].append(y^1)
            arcs[y].append(x^1)

    def short(s,t,avoid):
        assert s//2!=t//2 and all(q not in avoid for q in [s//2,t//2])
        todo = [(s,)]
        for path in todo:
            used = {x//2 for x in path} | avoid
            for y in arcs[path[-1]]:
                if y//2 in used:
                    continue
                if y==t:
                    return path+(t,)
                if len(path)<r and y//2!=t//2:
                    todo.append(path+(y,))
        raise RuntimeError("missing path")

    count = Counter()
    def vector(walk):
        assert len({x//2 for x in walk[:-1]})==len(walk)-1 and walk[0]==walk[-1]
        z = Counter()
        for x,t in zip(walk,walk[1:]):
            e = tuple(sorted((x,partner(t))))
            assert e in E
            z[e] += 1
            z[tuple(sorted((t,partner(t))))] -= 1
        return z

    root = 0
    ring = list(range(0,n,2))+[root]
    # In a general graph randomly reverse some pairs when those links exist.
    for i in range(1,side):
        if (ring[i]^1 in arcs[ring[i-1]] and ring[i+1] in arcs[ring[i]^1]
                and rnd.randrange(2)):
            ring[i] ^= 1
            count["reversed"] += 1
    target = vector(ring)
    proof = Counter()
    def add(walk,sign=1):
        assert len(walk)-1<=2*r+1
        v = vector(walk)
        proof.update({e:sign*w for e,w in v.items()})
        count["terms"] += 1
        count["max_length"] = max(count["max_length"],len(walk)-1)

    path = (root,ring[1])
    try:
        for i in range(1,side-1):
            x,y = ring[i],ring[i+1]
            q = short(root,x,{y//2})
            if path!=q:
                no = {t//2 for t in path[1:-1]+q[1:-1]}
                back = short(x,root,no)
                add(path+back[1:])
                add(q+back[1:],-1)
            via = q+(y,)
            dest = short(root,y,set())
            no = {t//2 for t in via[1:-1]+dest[1:-1]}
            back = short(y,root,no)
            add(via+back[1:])
            add(dest+back[1:],-1)
            path = dest
        add(path+(root,))
    except RuntimeError:
        # These small samples need not obey the full robust-repair hypothesis.
        return Counter(unavailable=1)
    assert dict((e,w) for e,w in proof.items() if w) == dict(target)
    count["identities"] += 1
    return count


def obstruction(name,i):
    """Check the empty rectangle on an arbitrary near matching."""
    rng = Random(5633550+i)
    n = 2*(3+i%7)
    V = set(range(n))
    x,y = 0,1
    mate = {v:v^1 for v in range(2,n)}
    H = nx.Graph()
    H.add_nodes_from(V)
    H.add_edges_from(mate.items())
    for v,w in combinations(sorted(V),2):
        if name=="balanced" and v%2==w%2:
            continue
        if rng.randint(0,99) < i%61:
            H.add_edge(v,w)
    A = {mate[v] for v in H[x] if v!=y}
    B = {mate[v] for v in H[y] if v!=x}
    blocked = not H.has_edge(x,y) and not any(v in A and mate[v] in B for v in A)
    def path(v,seen,left):
        for w in H[v]:
            if w==y:
                return True
            if w not in seen and mate[w] not in seen and left>1:
                if path(mate[w],seen|{w,mate[w]},left-1):
                    return True
        return False
    if path(x,{x},3):
        return Counter(quick=1)
    assert blocked
    assert not any(H.has_edge(v,w) for v in A for w in B)
    assert len(A)+len(B)==H.degree(x)+H.degree(y)
    c = Counter(failed=1)
    c["overlap" if len(A&B)>=2 else "disjoint_case"] += 1
    return c


def adjustments(p,seed):
    """All interval values whose residue is covered get a true combined subset."""
    rng = Random(18114+seed)
    d = rng.randint(1,p)
    a = rng.randint(0,p)
    bank = [d]*a + [-d]*(p-a)
    step = rng.choice([q for q in range(1,d+1) if d%q==0])
    gains = [step*rng.randint(-(p//step),p//step) for _ in range(3*d)]
    selected = []
    sums = {0}
    for g in gains:
        shifted = {(t+g)%d for t in sums}
        if shifted - sums:
            sums |= shifted
            selected.append(g)
    H = {x for x in range(d) if {(x+t)%d for t in sums}==sums}
    assert H <= sums and len(selected)<d
    skipped = Counter(gains)-Counter(selected)
    assert all(g%d in H for g in skipped)
    lo = sum(g for g in selected if g>0)-(p-a)*d
    hi = sum(g for g in selected if g<0)+a*d
    assert -p*p <= lo and hi <= p*p and hi-lo>=p
    values = {0}
    for g in bank+selected:
        values |= {t+g for t in values}
    need = [u for u in range(lo,hi+1) if u%d in H]
    assert set(need)<=values
    return Counter(required=len(need),proper=int(1<len(H)<d),mixed=int(0<a<p))


def examples():
    budget_check()
    for n in (2,3,10,17):
        for k in (1,2,3):
            assert rs.scaled_trace(nx.complete_graph(n),k)==(n-1)*(n*n)**(8*k)
            H = nx.complete_bipartite_graph(n,n)
            assert rs.scaled_trace(H,k)==(n*(2*n)**2)**(8*k)
    # Two blue groups and two universal vertices. Deleting the latter two
    # leaves odd cliques. The target uses one edge incident with each hub.
    H = nx.disjoint_union(nx.complete_graph(5),nx.complete_graph(5))
    H.add_edges_from((x,y) for x in (10,11) for y in range(x))
    assert min(dict(H.degree()).values())==6
    E = [(x,y,int(x>=10 or y>=10)) for x,y in H.edges]
    assert 2 in rs.trial(12,E,{0,5,10,11})
    assert gs.perfect(set(range(10)),E,range(len(E))) is None
    # A large independent shore and an unconstrained clique opposite it.
    J = nx.complete_bipartite_graph(6,6)
    J.add_edges_from(combinations(range(6,12),2))
    E = [(x,y,int(y>=6 and x>=6)) for x,y in J.edges]
    assert min(dict(J.degree()).values())==6 and rs.degree_sum(J)==12
    assert set(rs.trial(12,E,set()))=={0}
    assert gs.perfect(set(range(10)),E,range(len(E))) is None
    # Two balanced rectangles with arbitrary one-way extra edges.
    E = [(i,6+j,int(i>=3 and j<3)) for i in range(6) for j in range(6)
         if i>=3 or j<3]
    H = rs.underlying(12,E)
    assert rs.degree_sum(H,set(range(6)))==6
    assert set(rs.trial(12,E,set()))=={0}
    assert gs.perfect(set(range(12))-{5,6},E,range(len(E))) is None
    return True


def combined():
    """One explicit trial in a complete graph with both correction sets."""
    # Three switches of magnitude two and a later switch of gain one.
    colors = {}
    M = set()
    for ring,g in enumerate([2,-2,2,1]):
        v = 4*ring
        for j in range(2):
            base = (v+2*j,v+2*j+1)
            colors[base] = int(g<0)
            M.add(base)
            other = tuple(sorted((v+2*j+1,v+(2*j+2)%4)))
            colors[other] = int(j<g)
    W = set(range(16))
    # A remaining assignment with any cost from 11 through 14.
    for j in range(24):
        colors[16+2*j,17+2*j] = int(j<16)
        colors[tuple(sorted((17+2*j,16+(2*j+2)%48)))] = 1
    E = [(i,j,colors.get((i,j),0)) for i,j in combinations(range(64),2)]
    idx = {(i,j):k for k,(i,j,w) in enumerate(E)}
    V = set(range(64))
    R = V-W
    table = rs.interpolation(R,E,range(len(E)))
    assert min(table)==0 and max(table)==24
    assert max(y-x for x,y in zip(sorted(table),sorted(table)[1:]))<=3
    # Removing three reds can be paid for by +2 and +1.
    # Pick a guaranteed interior list entry, regardless of optimizer ties.
    cost = min(t for t in table if 8<=t<=11)
    t0 = cost+3
    for j in range(24):
        if j<t0:
            M.add((16+2*j,17+2*j))
        else:
            # Shift the other pairs by two to use blue off-diagonal links.
            q = t0 + (j-t0+2)%(24-t0)
            M.add(tuple(sorted((17+2*j,16+2*q))))
    assert valid(V,E,[idx[e] for e in M])==t0+2
    pin = {e for e in M if e[0] in W}
    for block in (0,12):
        pin -= {(block,block+1),(block+2,block+3)}
        pin |= {(block+1,block+2),(block,block+3)}
    joined = [idx[e] for e in pin]+list(table[cost])
    assert valid(V,E,joined)==t0+2
    local = gs.local_totals(W,E,range(len(E)))
    whole = gs.union_totals(local,table)
    assert t0+2 in whole and valid(V,E,whole[t0+2])==t0+2
    return len(table),len(whole)


def run(family,start,stop):
    cnt = Counter()
    for i in range(start,stop):
        if family in ("four","six") or family.startswith("mix_"):
            cnt.update(small(family,i))
        elif family in ("bip","general"):
            result = connectors(family,i)
            for k,v in result.items():
                if k.startswith("max"):
                    cnt[k] = max(cnt[k],v)
                else:
                    cnt[k] += v
        elif family in ("plain","balanced"):
            cnt.update(obstruction(family,i))
        elif family.startswith("delta_"):
            cnt.update(adjustments(int(family[6:]),i))
        else:
            raise ValueError(family)
        cnt["cases"] += 1
    return dict(cnt), {}


FAMILIES = {"four":4096, "six":32768, "mix_8":900, "mix_10":600, "mix_12":200,
            "bip":2000, "general":2000, "plain":20000, "balanced":20000,
            "delta_3":2000, "delta_7":2000, "delta_13":2000}

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--full",action="store_true")
    args = parser.parse_args()
    print("exceptional pieces",examples())
    print("two reserves",combined())
    for family,count in FAMILIES.items():
        print(family, run(family,0,count if args.full else 4)[0])
