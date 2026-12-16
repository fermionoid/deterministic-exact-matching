"""Internal checks of arithmetic, modular walks and path repairs."""
from collections import Counter
from itertools import combinations
from random import Random

import networkx as nx

from residue_window import interval, reserve
from verify_short_cycles import enumerate_totals, arcs, instance
from short_cycles import weight, verify


def arithmetic(p, mask):
    vals = [j+1 for j in range(p) if mask >> j & 1]
    copies = 2*((16*p+len(vals)-1)//len(vals))
    bank = vals * copies
    window = interval(p, bank)
    assert window
    # Independent arithmetic: bounded subset sums with binary splitting.
    bits = 1
    for x in vals:
        step, rem = 1, copies
        while rem:
            take = min(rem, step)
            bits |= bits << (x*take)
            rem -= take
            step *= 2
    d = window.d
    for off in range(-8*p, 8*p+1):
        q = window.centre + off*d
        assert bits >> q & 1
        sub = window.subset(q)
        assert all(x in vals and 0 <= n <= copies for x,n in sub.items())
        assert sum(x*n for x,n in sub.items()) == q
    return 16*p+1


def correction():
    """A later loss of 868, a signed correction of +4, then 864 paid early."""
    p = 9
    bank = [6] * (32*p)
    data = interval(p, bank)
    assert data.centre == 864 and data.d == 6
    gains = [2, 2, -4, 6]
    selected, table, stabilizer = reserve(6, gains)
    assert selected == [0,1] and stabilizer == {0,2,4}
    # Enter at the first loss >=864 using 107 eights and then two sixes.
    loss = 107*8+12
    assert loss == 868 and loss-6 < data.centre
    z = sum(gains[i] for i in table[loss % 6])
    back = data.subset(loss-z)
    assert loss == sum(k*v for v,k in back.items()) + z
    # Build actual alternating rings for both assignments.
    E = []
    M = []
    alt = []
    start = 0
    def add(k, active, prefer_switch=False):
        nonlocal start
        L = max(2, abs(k))
        for i in range(L):
            a = start+i
            standard = (a,a,int(i < -k))
            other = (a,start+(i+1)%L,int(i < k))
            pos = len(E) + int(prefer_switch)
            E.extend((other,standard) if prefer_switch else (standard,other))
            M.append(pos)
            alt.append(pos + (1 - 2*int(prefer_switch)) if active else pos)
        start += L
    for i in range(len(bank)):
        add(6, i < back[6], True)
    for j, x in enumerate(gains):
        add(x, j in table[loss % 6])
    for x in [-8]*107 + [-6]*2:
        add(x, True)
    assert M > alt and verify(start,E,M) == verify(start,E,alt) == loss + 4
    return start, data.centre, loss, z, dict(back)


def subgroup(n, seed):
    """Generate all switch gains on short cycles, test modulo arbitrary d."""
    rng = Random(8114593+seed)
    D = nx.DiGraph()
    D.add_nodes_from(range(n))
    for j in range(n):
        D.add_edge(j,(j+1) % n)
        D.add_edge((j+1) % n,j)
        D.add_edge(j,0)
        D.add_edge(0,j)
    for _ in range(n//2):
        i,j = rng.sample(range(n),2)
        D.add_edge(i,j)
    modulus = rng.randint(2,14)
    step = rng.choice([k for k in range(1,modulus+1) if modulus % k == 0])
    potential = [rng.randint(-3,3) for _ in D]
    for i,j in D.edges:
        D[i][j]["gain"] = potential[i]-potential[j] + step*rng.randint(-2,2)
    L = nx.diameter(D)
    costs = []
    for C in nx.simple_cycles(D):
        gain = sum(D[u][v]["gain"] for u,v in zip(C,C[1:]+C[:1]))
        costs.append((len(C), gain))
    # These auxiliary residue switches are independent of the test component.
    all_gains = [t for n0,t in costs if n0 <= 2*L+1]
    chosen, table, H = reserve(modulus, all_gains * modulus)
    assert all(t % modulus in H for _,t in costs)
    assert all(sum(all_gains[j % len(all_gains)] for j in val)%modulus == k
               for k,val in table.items())
    return Counter(cycles=len(costs), long=sum(l > 2*L+1 for l,t in costs),
                   proper=int(1 < len(H) < modulus))


def repaired(n,E,M):
    """Check the interpolation path from a fixed solution to other solutions."""
    A = arcs(n, E, M)
    G = nx.DiGraph()
    G.add_nodes_from(range(n))
    G.add_edges_from((u,v) for u in range(n) for v,_,_ in A[u])
    # Compute the necessary expansion factor directly in the allowed graph.
    parts = list(nx.strongly_connected_components(G))
    nr = {u:j for j,C in enumerate(parts) for u in C}
    keep = [i for i,(u,v,_) in enumerate(E)
            if nr[u] == nr[next(j for j in range(n) if E[M[j]][1] == v)]]
    c = 1
    for C in parts:
        cols = {E[M[j]][1] for j in C}
        for shore, names in enumerate((C, cols)):
            for k in range(1, len(C)//2+1):
                for U in combinations(names,k):
                    nb = {E[i][1-shore] for i in keep if E[i][shore] in U}
                    assert len(nb) > k
                    c = max(c, (len(nb)-1)//(len(nb)-k))
    D = 2*c*(2*n-1).bit_length()+1
    assert all(nx.diameter(G.subgraph(C)) <= D for C in parts)
    local = Counter()
    ends = {E[i][1]:j for j,i in enumerate(M)}
    for N in enumerate_totals(n, E).values():
        perm = {j: ends[E[i][1]] for j,i in enumerate(N)}
        untouched = set(range(n))
        base = set(M)
        old = weight(E,M)
        while untouched:
            root = min(untouched)
            C = []
            j = root
            while j in untouched:
                untouched.remove(j)
                C.append(j)
                j=perm[j]
            for h in range(1,len(C)):
                T = (base - {M[u] for u in C[:h+1]}) | {N[u] for u in C[:h]}
                H = nx.DiGraph()
                for i in keep:
                    u,v,_ = E[i]
                    x,y = (n+v,u) if i in T else (u,n+v)
                    H.add_edge(x,y,idx=i)
                route = nx.shortest_path(H,C[h],n+E[M[root]][1])
                assert len(route)//2 <= D
                Q = T ^ {H[u][v]["idx"] for u,v in zip(route,route[1:])}
                now = verify(n,E,Q)
                assert abs(now-old) <= 2*D+1
                local["repairs"] += 1
                old = now
            base.difference_update(M[u] for u in C)
            base.update(N[u] for u in C)
            now = verify(n,E,base)
            assert abs(now-old) <= 2*D+1
            old = now
        assert base == set(N)
    return local


def run(family, start, stop):
    cnt = Counter()
    kind, n = family.split("_")
    n = int(n)
    for i in range(start,stop):
        cnt["cases"] += 1
        if kind == "coins":
            cnt["sums"] += arithmetic(n,i+1)
        elif kind == "cycle":
            cnt.update(subgroup(n,i))
        elif kind == "repair":
            _, E = instance("mix_"+str(n), i)
            M = next(iter(enumerate_totals(n,E).values()))
            cnt.update(repaired(n,E,M))
        else:
            raise ValueError(family)
    return dict(cnt), {}


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print("correction", correction())
    for family,size in ([("coins_"+str(i),(1<<i)-1) for i in range(1,11)]
                        + [("cycle_8",300), ("cycle_10",250), ("repair_6",500), ("repair_8",200)]):
        print(family, run(family, 0, size if args.full else min(4,size))[0])
