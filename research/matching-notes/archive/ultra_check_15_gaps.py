"""Adversarial instances for the filled rows, with independent matching enumeration."""
from itertools import product
from collections import Counter
from ultra_check_15_oracle import Exact, Monitor, expanded, even


def block(q, simple=False, chord=False):
    # On C_(4q), orientation A costs 0..q-1, orientation B costs q+1..2q.
    n = 4*q
    E = [(i,(i+1)%n,i%2) for i in range(n)]
    for i in range(2*q-2):
        a,b,c = i,i+1,1-i%2
        if simple:
            E.extend([(a,n,c),(n,n+1,0),(n+1,b,0)])
            n += 2
        else:
            E.append((a,b,c))
    if chord:
        E.append((1,3,1))
    if simple:
        order = []
        for i in range(4*q):
            order.append(i)
            if i < 2*q-2:
                order.extend([4*q+2*i,4*q+2*i+1])
        rank = {v:j for j,v in enumerate(order)}
        assert len(rank)==n and rank[0]==0
        E = [(rank[a],rank[b],w) for a,b,w in E]
    oracle = Exact(n,E)
    assert oracle.pm(oracle.full) == set(range(2*q+1))-{q}
    for i,(u,v,c) in enumerate(E):
        assert bool(oracle.pm(oracle.full^(1<<u)^(1<<v))) == (not chord or i!=len(E)-1)
    return n,E


def instance(q, steps, c=1, copies=1, simple=False, chord=False, reverse=False):
    E = []
    for i,diff in enumerate(steps):
        E.extend([(2*i,2*i+1,int(diff==1)),(2*i+1,2*i+2,int(diff==-1))])
    x = 2*len(steps)
    n = x+1
    m, edges = block(q,simple,chord)
    groups = []
    for _ in range(copies):
        groups.append(frozenset(range(n,n+m)))
        E.extend((a+n,b+n,w) for a,b,w in edges)
        E.append((x,n,c))
        n += m
    if reverse:
        E = [(a,b,1-w) for a,b,w in E]
    src = Exact(n,E)
    assert src.ok
    return src,groups


def weaker():
    stats = Counter()
    for k in range(1,9):
        for simple,reverse,other in product([False,True],repeat=3):
            steps = [1]*(k-int(other))
            src, (Q,) = instance(k,steps,simple=simple,reverse=reverse)
            d = int(other)^int(reverse)
            L = [(d,) for _ in src.rows]
            for u in range(2,2*len(steps)+1,2):
                L[u] = ()
            L[0] = (int(reverse),)
            bad = {v for v in src.D if d not in L[v]}
            assert len(bad) == k
            S = src.costs(Q)
            z = len(Q)//2-k if reverse else k
            assert z in expanded(S,k-1)[1]-S and z not in expanded(S,k)[1]
            t = k if not reverse else (src.n+1)//2-k
            assert t not in src.answer(L)
            assert t-1 in src.answer(L) and t+1 in src.answer(L)
            # In the branch h=0, force the matched path pairs incident to bad vertices.
            assert {v for v in range(0,2*len(steps)+1,2) if v != 0} <= bad
            w = sum(src.E[i][2] for i in range(1,2*len(steps),2))
            assert t == w + L[0][0] + z
            stats['p_k_false_positives'] += 1
            if k<=2 or (k==3 and not simple and not other):
                solver = Monitor(src,stats)
                result = solver.run(L,d)
                assert t not in result
    print('weaker',dict(sorted(stats.items())),flush=True)


def certify():
    # For X leaving 0, check all adversarial F simultaneously.
    # To kill t, h=0 cannot work with e and no vertex in Q with d.
    # Else at least k+1 vertices outside Q must be blocked.
    stats = Counter()
    for k in range(4):
        for ell in range(6):
            for steps in product((-1,0,1),repeat=ell):
                for c in (0,1):
                    src, (Q,) = instance(k+1,steps,c)
                    w = steps.count(-1)
                    S = src.costs(Q)
                    assert k+1 in expanded(S,k)[1] - S
                    for e,d in product([0,1],repeat=2):
                        t = w+e+k+1
                        stats['checks'] += 1
                        assert t-e not in src.rows[0]
                        good = {i for i in src.D if t-d in src.rows[i]}
                        if good & Q:
                            stats['block'] += 1
                        else:
                            assert len(good) > k, (k,steps,c,e,d,t,good,src.E)
                            stats['outside'] += 1
                            if len(good)==k+1:
                                stats['sharp'] += 1
    print('all_F',dict(sorted(stats.items())),flush=True)


def test_fill():
    stats = Counter()
    for k in range(4):
        q = k+1
        for reverse in [False,True]:
            for mode in ['eq','more','zero','other','inside','repeat','inside_chord']:
                d = int(reverse)
                e = d
                if mode in ['eq','more','repeat']:
                    steps = [1]*q
                    if mode == 'more':
                        steps += [1]
                    if mode == 'repeat':
                        steps = [1,-1] + steps
                    bad = {2*(len(steps)-i) for i in range(k)}
                elif mode in ['zero','other']:
                    steps = [1]*k
                    d = 1-d
                    if mode == 'zero':
                        bad = set(range(2,2*k+1,2))
                    else:
                        if not k:
                            continue
                        bad = set(range(0,2*k,2))
                else:
                    steps = [0]*k
                    bad = set(range(2,2*k+1,2))
                src,(Q,) = instance(q,steps,c=1,chord=mode=='inside_chord',reverse=reverse)
                L = [(() if i in bad else (d,)) for i in range(src.n)]
                L[0] = (e,) if 0 in bad or d==e else (0,1)
                assert len(bad)==k and bad<=src.D
                solver = Monitor(src,stats)
                solver.L = L
                solver.truth = src.answer(L)
                solver.default,solver.D,solver.bad = d,src.D,bad
                X = frozenset(range(1,2*len(steps),2))
                T = solver.tail(Q,k)
                assert T[q] is None
                v,f,N = solver.realize([Q],[T],(q,),X,0,e)
                assert f == d
                if mode.startswith('inside'):
                    assert v in Q and solver.count['inside']==1
                else:
                    assert v not in Q
                    assert solver.count['prefix_high' if reverse else 'prefix_low']==1
                if mode=='zero':
                    assert v==0
                if mode=='eq':
                    assert v==2
                stats.update(solver.count)
                stats['direct_calls'] += 1
                if k<=2:
                    solver.run(L,d,both=True)
                    o = src.n
                    edges = list(src.E)+[(i,o,w) for i,row in enumerate(L) for w in row]
                    even(o+1,edges,o,d,stats)
    print('fill',dict(sorted(stats.items())),flush=True)


def shifts():
    stats = Counter()
    for k in [0,1,2]:
        q = k+1
        for copies in [2,3,4]:
            src,parts = instance(q,[0]*k,c=0,copies=copies,chord=True)
            bad = set(range(2,2*k+1,2))
            L = [(() if v in bad else (0,)) for v in range(src.n)]
            solver = Monitor(src,stats)
            solver.L = L
            solver.truth = src.answer(L)
            solver.default,solver.D,solver.bad = 0,src.D,bad
            M = frozenset(range(1,2*k,2))
            assert solver.parts(frozenset(range(2*k+1,src.n))) == parts
            tables = [solver.tail(Q,k) for Q in parts]
            for choice in product(*tables):
                solver.realize(parts,tables,choice,M,0,0)
                stats['product_calls'] += 1
            assert solver.count['shift'] > 0
            stats.update(solver.count)
            solver.run(L,0,both=True)
    print('shifts',dict(sorted(stats.items())),flush=True)


if __name__ == '__main__':
    weaker()
    certify()
    test_fill()
    shifts()
