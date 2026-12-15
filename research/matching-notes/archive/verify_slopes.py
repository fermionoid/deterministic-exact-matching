"""Independent small-instance checks for sections 32.2 and 33.

For the latter test, use the normalization of section 33.3 up to y(D)>0
and y(uv)+y(vu)=1. Nonnegative cycle sums and integer arc costs let us
apply integer shortest-path potentials, so both arcs are 0 or 1. Enumerate
the resulting orientations. Check (19) by exact slope intervals on ALL
permutations, then compare with brute force 3-coloring.
"""
from itertools import combinations, permutations, product


def ten_vertices():
    endpoints = "01 03 04 05 12 13 17 26 27 34 36 45 46 57".split()
    weights = (2,0,0,0,0,0,0,1,0,1,0,0,1,1)
    edges = [(int(u),int(v),w) for (u,v),w in zip(endpoints,weights)]
    edges[0] = (0,8,1)
    edges.extend([(8,9,0),(9,1,1)])
    matches = [m for m in combinations(range(len(edges)),5)
               if len({v for i in m for v in edges[i][:2]})==10]
    costs = [sum(edges[i][2] for i in m) for m in matches]
    assert costs==[5,2,2,1,1,2,1,2]
    signs = (1,-1,-1,1,1,-1,1,-1)
    assert all(sum(s for m,s in zip(matches,signs) if e in m)==0
               for e in range(len(edges)))
    assert sum(s*((w-3)//4) for w,s in zip(costs,signs))==1
    print("10 vertices, all matching costs",costs)


def three_color(n,edges):
    return any(all(c[u]!=c[v] for u,v in edges)
               for c in product(range(3),repeat=n))


def direction(n,edges):
    k,B = 2*n,3*n-1
    T = (B+1)//2
    arcs = {(u,v):2*i for i,(u,v) in enumerate(edges)}
    arcs.update({(v,u):2*i+1 for i,(u,v) in enumerate(edges)})
    moves = []
    for perm in permutations(range(n)):
        selected = [(i,j) for i,j in enumerate(perm) if i!=j]
        if selected and all(e in arcs for e in selected):
            d = k*len(selected)-B
            moves.append((sum(1<<arcs[e] for e in selected),d))
    for orientation in product((0,1),repeat=len(edges)):
        charged = sum(1<<(2*j+v) for j,v in enumerate(orientation))
        # For m=0 we need 0<lambda<1/B and mu>0. For m>=2 we
        # need (y-1)/d<lambda and mu<y/(d+T). It suffices to test
        # these open intervals for nonemptiness. t=0,T are extremal.
        for selected,d in moves:
            y = bin(charged & selected).count("1")
            if y<=0 or (y-1)*B>=d:
                break
        else:
            # The specific slopes in 33.2 work too.
            for selected,d in moves:
                y = bin(charged & selected).count("1")
                assert (y-1)*3*k<2*d and y*(k*n+T+1)>d+T
            return True
    return False


def test():
    ten_vertices()
    total = count = 0
    for n in (3,4,5):
        pairs = list(combinations(range(n),2))
        for mask in range(1,1<<len(pairs)):
            edges = [e for i,e in enumerate(pairs) if (mask>>i)&1]
            color = three_color(n,edges)
            assert color==direction(n,edges), (n,edges)
            total += 1
            count += color
    print("input graphs",total,"with a direction",count,"without",total-count)


if __name__=="__main__":
    test()
