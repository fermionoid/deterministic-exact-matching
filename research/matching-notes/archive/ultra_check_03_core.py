"""Independent checks for minimum assignments, face support and walk quotient."""
from itertools import product, permutations
from fractions import Fraction
from random import Random
from port_network import _sparse_optimal, _allowed, short_objective, identifications
from ultra_check_03_cases import certify, raw_spectrum


def all_pm(n, edges):
    by = {}
    for e,(i,j,w) in enumerate(edges):
        by.setdefault((i,j), []).append(e)
    for assignment in permutations(range(n)):
        yield from product(*(by.get((i,j), ()) for i,j in enumerate(assignment)))


def compare_opt(n, edges):
    result = _sparse_optimal(n,edges)
    pms = {pm:sum(edges[e][2] for e in pm) for pm in all_pm(n,edges)}
    if not pms:
        assert result is None
        return 0
    value = min(pms.values())
    assert pms[result]==value
    support = {e for pm in pms if pms[pm]==value for e in pm}
    assert support == _allowed(n,edges,result)
    return 1


def opt():
    count = 0
    for code in product((None,-1,0,1), repeat=9):
        edges = [(i//3,i%3,w) for i,w in enumerate(code) if w is not None]
        count += compare_opt(3, edges)
    print('ternary weights + absent: tried', 4**9, 'feasible', count)
    rng = Random(230303)
    count = 0
    for _ in range(500):
        n = rng.randrange(1,7)
        phi, psi = [[rng.randrange(-(1<<650), 1<<650) for _ in range(n)] for _ in range(2)]
        edges = [(i,j,phi[i]+psi[j]+rng.randrange(-4,5)*(1<<213))
                 for i in range(n) for j in range(n)
                 for _ in range(rng.choice([0,0,1,1,2]))]
        rng.shuffle(edges)
        count += compare_opt(n,edges)
    print('parallel, high-bit tests 500, feasible', count)


def signed_cycles(n, edges):
    adj = [[] for _ in range(2*n)]
    for e,(x,y,w) in enumerate(edges):
        adj[x].append((y+n,e))
        adj[y+n].append((x,e))
    for root in range(n):
        def visit(x, active, used):
            for v,e in adj[x]:
                if e in used or v < root:
                    continue
                if v == root:
                    if used[0] > e:
                        continue
                    vec = [0]*len(edges)
                    for k,f in enumerate(used+[e]):
                        vec[f] = (-1)**k
                    yield len(used)+1,vec
                elif v not in active:
                    yield from visit(v,active|{v},used+[e])
        yield from visit(root,{root},[])


def remainder(rows, v):
    w = list(v)
    for p in sorted(rows):
        if w[p]:
            w = [u-w[p]*a for u,a in zip(w,rows[p])]
    return tuple(w)


def walk_checks():
    rng = Random(301)
    comparisons = cycles = layers = 0
    for trial in range(90):
        n = 2+trial%4
        E = [(i, (i+offset)%n, 0) for i in range(n) for offset in (0,1)]
        E += [(rng.randrange(n),rng.randrange(n),rng.randrange(-6,7))
              for _ in range(rng.randrange(1,7))]
        rng.shuffle(E)
        pms = list(all_pm(n,E))
        C = list(signed_cycles(n,E))
        rows = {}
        for h in range(2,2*n+1,2):
            w = short_objective(n,E,h)
            for length,z in C:
                if length<=h:
                    assert sum(a*b for a,b in zip(w,z)) == 0
                    cycles += 1
                if length==h:
                    rest = remainder(rows,z)
                    if any(rest):
                        p = next(i for i,a in enumerate(rest) if a)
                        rows[p] = tuple(Fraction(a)/rest[p] for a in rest)
            fwd, rev = {}, {}
            for pm in pms:
                r = remainder(rows,[int(i in pm) for i in range(len(E))])
                y = sum(w[i] for i in pm)
                assert fwd.setdefault(r,y)==y and rev.setdefault(y,r)==r
                comparisons += 1
            layers += 1
    print('short walk: graphs 90, graph/limits',layers,
          'cycle tests', cycles, 'matching evaluations',comparisons)


def affine():
    rng = Random(391)
    count = certs = unknown = 0
    for trial in range(28):
        k = 2 + trial%2
        m = 2 + (trial%3 == 0)
        # Loops and a directed chain of unusable inter-node arcs, sometimes a return.
        arcs = [(i,i) for i in range(k)]+[(i,i+1) for i in range(k-1)]
        closed = trial%4 < 2
        if closed:
            arcs += [(k-1,0),(0,1)]
        l = m+1
        n = m*(k+l*len(arcs))
        alpha = [rng.randrange(-5,6) for _ in range(n)]
        beta = [rng.randrange(-5,6) for _ in range(n)]
        E = [(i,i,alpha[i]+beta[i]) for i in range(n)]
        for ix,(s,t) in enumerate(arcs):
            path = [s]+list(range(k+ix*l,k+(ix+1)*l))+[t]
            for a,b in zip(path,path[1:]):
                charge = rng.randrange(-2,3)
                for u in range(m):
                    for shift in (0,1):
                        i,j = m*a+u,m*b+(u+shift)%m
                        w = charge if s==t or closed else rng.randrange(-99,100)
                        E.append((i,j,w+alpha[i]+beta[j]))
                        if rng.randrange(15)==0:
                            E.append(E[-1])
        # Interleave a junction and its outward arms to limit the
        # number of partial column sets in the independent oracle.
        order = []
        for vertex in range(k):
            order.extend(range(m*vertex,m*(vertex+1)))
            for ix,(s,t) in enumerate(arcs):
                if s==vertex:
                    order.extend(range(m*(k+ix*l),m*(k+(ix+1)*l)))
        row_id = {v:i for i,v in enumerate(order)}
        assert sorted(order)==list(range(n))
        truth = raw_spectrum(n,[(row_id[i],j,w) for i,j,w in E])
        rng.shuffle(E)
        if trial%2:
            E = [(j,i,w) for i,j,w in E]
        g = next(identifications(n,E))
        assert g.width==m
        yes,upper = g.costs()
        certify(n,E,yes)
        assert set(yes) <= truth <= upper
        count += 1
        certs += len(yes)
        unknown += len(upper-yes.keys())
    print('affine raw spectrum: graphs', count,'certified',certs,'undecided',unknown)


if __name__=='__main__':
    walk_checks()
    affine()
    opt()
