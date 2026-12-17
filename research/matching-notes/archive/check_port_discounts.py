"""Tests for marked-chain recovery, including the numerical independent-review example."""
from port_network import identifications, _sparse_optimal
from check_port_network import expand
from check_spectrum_monoid import all_costs
from random import Random
from itertools import product


def obstruction(m=6, L=128, a=(1,15,32), g=2, target_factor=72):
    side = m*(1+L*len(a))
    base = side//2-g*target_factor
    switched = {m*(1+i*L+t)+j for i,w in enumerate(a)
                for t in range(g*w) for j in range(m)}
    red = set(sorted(set(range(side))-switched)[:base])
    assert len(red)==base
    graph = [(i,i,int(i in red)) for i in range(side)]
    for i,w in enumerate(a):
        path = [0]+list(range(1+i*L,1+(i+1)*L))+[0]
        for t,(u,v) in enumerate(zip(path,path[1:])):
            for j in range(m):
                r = u*m+j
                for k in (j,(j+1)%m):
                    graph.append((r,v*m+k,int(r in red or r in switched)))
            if i==len(a)-1 and 1<=t<g:
                graph.append((u*m,v*m+2,0))
    return side,graph,base


def check():
    from port_discounts import prices,spectrum
    rng = Random(212)
    calls = cnt = 0
    for n in range(1,8):
        for _ in range(80):
            edges = [(u,v,rng.randrange(-25,25)) for u in range(n) for v in range(n)
                     for _ in range(rng.choice((0,0,1,1,1,2)))]
            truth = all_costs(n,edges)
            pm = _sparse_optimal(n,edges)
            assert (pm is None)==(not truth)
            if truth:
                assert sum(edges[e][2] for e in pm)==min(truth)
                assert sorted(edges[e][1] for e in pm)==list(range(n))
    for trial in range(32):
        m = rng.choice((2,3,4))
        links = [(0,0,i) for i in (2,7,10)]
        extra = rng.randrange(1,5)
        n,E,base = expand(1,links,m,rng,mode="marked",extra=extra,transpose=bool(calls%2))
        if trial>=20:
            # Add signed exceptions to all three arms in the interior, and
            # allow positive and negative events within the very same step.
            n,E,base = expand(1,links,m,rng,mode="uniform",extra=2*m+1)
            clean = next(identifications(n,E))
            for arm in clean.links:
                for k in range(m-1,len(arm)-m):
                    step = clean.steps[arm[k],arm[k+1]]
                    i,j,w = E[step[0]]
                    E.append((i,j,w+rng.choice([-1,1])))
                    if rng.randrange(2):
                        E.extend([(i,j,w-1),(i,j,w+1)])
            rng.shuffle(E)
        # Reverse the shore change in the objective by using the same zero
        # diagonals, so the residual cost per step is unchanged.
        g = next(identifications(n,E))
        solved = prices(g)
        assert solved is not None
        ref = open_truth(g)
        assert set(solved)==ref
        for v,pm in solved.items():
            g.check(pm,v)
        calls+=1
        cnt+=len(solved)
    print('sparse optima checked',560,'small networks',calls,'witnesses',cnt)
    # Regression cases from the independent review. Every choice of cut
    # and either input shore should reach the same certified full spectrum.
    for red in ({(2,2),(2,4),(2,5),(4,6)}, {(2,4),(4,6)}):
        plain = [(i,j,int((i,j) in red)) for i in range(8)
                 for j in (i, (i//2*2+2)%8, (i//2*2+3)%8)]
        for rotation,reverse in product((0,2,4,6),(0,1)):
            E=[((u+rotation)%8,(v+rotation)%8,w) for i,j,w in plain
               for u,v in ([(j,i)] if reverse else [(i,j)])]
            ans = spectrum(8,E)
            assert set(ans)==all_costs(8,E)
            for c,pm in ans.items():
                assert [E[e][0] for e in pm]==list(range(8))
                assert sum(E[e][2] for e in pm)==c
        witness_graph = next(identifications(8,plain))
        for c,pm in spectrum(8,plain).items():
            try:
                witness_graph.check([e-len(plain) for e in pm],c)
            except ValueError:
                pass
            else:
                raise AssertionError("negative edge IDs were accepted")
    print('orientation and cut regressions',16)
    n,E,base = obstruction()
    g = next(identifications(n,E))
    truth = {base+2*(x+15*y+32*z)-d for x,y,z in product(range(7),repeat=3)
             if x+y+z<=6 for d in range(1+int(z>0))}
    ans = prices(g)
    assert set(ans)==truth and n//2 not in ans
    reverse_ans = spectrum(n,[(j,i,w) for i,j,w in E])
    assert set(reverse_ans)==truth
    for v,pm in reverse_ans.items():
        assert [E[e][1] for e in pm]==list(range(n))
        g.check(pm,v)
    for v,pm in ans.items():
        g.check(pm,v)
    print('vertices',2*n,'edges',len(E),'spectrum',len(ans),'target',n//2,
          'neighbors',max(v for v in ans if v<n//2),min(v for v in ans if v>n//2))


def open_truth(g):
    """Enumerate all local step matchings by bit mask with shared-port consistency."""
    common = g.junctions[0]
    assert len(g.junctions)==1
    base = sum(g.edges[e][2] for e in g.diagonal)
    owner = {g.edges[e][1]:i for i,e in enumerate(g.diagonal)}
    keys = {i:j for layer in g.groups for j,i in enumerate(layer)}
    def options(a,b):
        use = {i:[] for i in g.groups[a]}
        for e in g.steps[a,b]:
            i,j,w = g.edges[e]
            use[i].append((1<<keys[owner[j]],w-g.edges[g.diagonal[i]][2]))
        choices = set()
        def rec(d,ms,mt,w):
            if d==g.width:
                choices.add((ms,mt,w))
                return
            rec(d+1,ms,mt,w)
            for bit,v in use[g.groups[a][d]]:
                if not bit&mt:
                    rec(d+1,ms|(1<<d),mt|bit,w+v)
        rec(0,0,0,0)
        ret = {}
        for s,t,v in choices:
            ret.setdefault(s,[]).append((t,v))
        return ret
    dp = {(0,0,base)}
    for path in g.links:
        runs = {(s,s,0) for s in range(1<<g.width)}
        for a,b in zip(path,path[1:]):
            opt = options(a,b)
            runs = {(s,t,c+v) for s,i,c in runs for t,v in opt.get(i,[])}
        dp = {(x|s,y|t,c+z) for x,y,c in dp for s,t,z in runs if not x&s and not y&t}
    return {c for x,y,c in dp if x==y}


if __name__=='__main__':
    check()
