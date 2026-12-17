"""Independent direct checks on actual expanded graphs and their input networks."""
from random import Random
from itertools import permutations, combinations
from port_network import identifications,short_objective
from check_spectrum_monoid import all_costs


def expand(count, links, m, rng, mode="affine", extra=0, transpose=False):
    # The first step of each expansion is charged; row/column potentials
    # make the hidden prices unavailable by simply reading the edge labels.
    num, paths = count, []
    for a,b,c in links:
        k = m+1+rng.randrange(2)+extra
        paths.append([a]+list(range(num,num+k))+[b])
        num += k
    size = m*num
    left = list(range(size))
    right = list(range(size))
    rng.shuffle(left)
    rng.shuffle(right)
    p,q = [rng.randrange(-7,8) for _ in left],[rng.randrange(-7,8) for _ in right]
    if mode!="affine":
        p = q = [0]*size
    edges = []
    def put(i,j,c):
        row,col = (right[j],left[i]) if transpose else (left[i],right[j])
        edges.append((row,col,c+p[i]+q[j]))
    for i in range(size):
        put(i,i,0)
    mods = []
    for no,(path,link) in enumerate(zip(paths,links)):
        for idx,(a,b) in enumerate(zip(path,path[1:])):
            lt = list(range(a*m,(a+1)*m))
            rt = list(range(b*m,(b+1)*m))
            rng.shuffle(lt)
            rng.shuffle(rt)
            pairs = {(lt[i],rt[(i+s)%m]) for i in range(m) for s in range(2)}
            if rng.randrange(2):
                pairs.add((lt[-1],rt[1]))
            for i,j in sorted(pairs):
                cost = link[2] if idx==0 else 0
                put(i,j,cost)
                if rng.randrange(12)==0:
                    put(i,j,cost)
            if mode=='marked' and no==0 and idx<extra+1:
                put(lt[0],rt[-1],(link[2] if idx==0 else 0)-1)
                mods.append(edges[-1])
    rng.shuffle(edges)
    return size,edges,sum(p)+sum(q)


def instances():
    graphs = [
        (1,[(0,0,1)]),
        (2,[(0,1,-2),(1,0,3)]),
        (1,[(0,0,1),(0,0,3),(0,0,4)]),
        (3,[(0,1,2),(1,0,1),(1,2,1),(2,2,-4),(2,1,4),(0,1,0)]),
        (4,[(0,0,0),(1,1,1),(2,2,1),(3,3,6),(1,2,4),(0,1,6),(2,3,2)]),
        (3,[(0,1,1),(1,0,0),(0,2,-4),(2,0,-2),(2,1,1),(1,2,0)]),
    ]
    rng = Random(413)
    for _ in range(14):
        k = rng.randrange(1,6)
        links = [(i,(i+1)%k,rng.randrange(-2,4)) for i in range(k)]
        links += [(rng.randrange(k),rng.randrange(k),rng.randrange(-2,4))
                  for i in range(rng.randrange(1,4))]
        graphs.append((k,links))
    return graphs


def check():
    rng = Random(45879)
    cases = recovered = exact = verified = full = 0
    for k,links in instances():
        costs = all_costs(k,links+[(i,i,0) for i in range(k)])
        for m in [2,3,4]:
            n,E,base = expand(k,links,m,rng,transpose=bool(cases%2))
            truth = {base}
            for _ in range(m):
                truth = {x+y for x in truth for y in costs}
            if n<=14:
                assert truth == all_costs(n,E)
                full+=1
            cases += 1
            got = next(identifications(n,E))
            assert got.width==m
            recovered += 1
            yes,maybe = got.costs()
            assert set(yes)<=truth<=maybe
            for v,pm in yes.items():
                assert sorted(E[i][0] for i in pm)==list(range(n))
                assert sorted(E[i][1] for i in pm)==list(range(n))
                assert sum(E[i][2] for i in pm)==v
                verified += 1
            exact += set(yes)==maybe
            if m<=3 and k==1:
                for p in got.links:
                    for t in range(m+1):
                        for X in combinations(got.groups[p[0]],t):
                            for Y in combinations(got.groups[p[-1]],t):
                                z = got.route(p,X,Y)
                                rows = {E[i][0] for i in z}
                                cols = {E[i][1] for i in z}
                                assert len(rows)==len(cols)==len(z)==(len(p)-2)*m+t
    print(dict(regions=cases, recovered=recovered, completed=exact,
               witness_count=verified, full_expanded_enumeration=full))


if __name__=="__main__":
    check()
