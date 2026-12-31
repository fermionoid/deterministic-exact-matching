"""Distinguish theorem boundaries, weakened variants and Python stack limits."""
import sys
from many_forbidden import Many, spectrum, hub
from ultra_check_15_oracle import Exact, expanded


def micro():
    E = [(0,1,1),(1,2,0),(2,3,1),(3,4,0),(4,5,1),(5,6,0),(6,3,1)]
    src = Exact(7,E)
    Q = frozenset(range(3,7))
    assert src.ok and src.D=={0,2,4,6} and src.costs(Q)=={0,2}
    L = [(0,) if v!=2 else () for v in range(7)]
    assert expanded(src.costs(Q),0)[1]=={1}
    assert src.answer(L)=={0,2,3}
    ans = spectrum(7,E,L)
    assert set(ans)==src.answer(L)
    for t,x in ans.items():
        src.witness(x,L,t)
    L[2]=(0,)
    assert src.rows[0]=={0,2} and src.answer(L)=={0,1,2,3}
    ans = spectrum(7,E,L)
    assert set(ans)==src.answer(L)
    src.witness(ans[1],L,1)
    assert ans[1][0]==2
    print('micro',src.rows,ans[1])

    E2 = E+[(3,4,0),(4,5,1)]
    src2 = Exact(7,E2)
    L[2]=()
    assert src2.ok and src2.answer(L)=={0,2,3}
    for M,t in [([3,5],0),([7,5],0),([4,6],2),([8,6],2)]:
        src2.check(M,t,Q)
    assert set(spectrum(7,E2,L))==src2.answer(L)
    print('multiplicity',sorted(src2.answer(L)))

    E3 = [(0,1,0),(1,2,0),(1,3,0)] + E[3:]
    src3 = Exact(7,E3)
    L = [(0,)]*7
    assert src3.D=={0,2} and not src3.ok and src3.answer(L)=={0,2}
    try:
        spectrum(7,E3,L)
    except ValueError as exc:
        assert str(exc)=='vertices outside active part'
    else:
        raise AssertionError('missing coverage rejection')
    G = E3+[(7,v,0) for v in range(7)]
    assert Exact(8,G).pm(255)=={0,2}
    try:
        hub(8,G,7)
    except ValueError as exc:
        assert str(exc)=='vertices outside active part'
    else:
        raise AssertionError('missing hub coverage rejection')
    print('inactive',sorted(src3.answer(L)))


def distance():
    # A long alternating cycle has a wide numerical span but only two costs.
    for k in range(1,5):
        s = k+1
        r = 2*s
        base = 2*s+1
        E = [(i,i+1,1-i%2) for i in range(base)]
        E += [(base+i,base+(i+1)%(2*r),i%2) for i in range(2*r)]
        src = Exact(base+2*r,E)
        F = set(range(2,2*k,2))|{2*s}
        L = [(() if v in F else (0,)) for v in range(src.n)]
        assert F<=src.D and len(F)==k and src.ok
        assert src.costs(range(base,src.n))=={0,r} and s not in src.answer(L)
        assert s-1 in src.answer(L) and s+1 in src.answer(L)
        if k==1:
            assert set(spectrum(src.n,E,L))==src.answer(L)
    print('distance counterexamples',4)


def prisms():
    for k in (1,2,3,4):
        m = 5*k-1
        E = []
        pins = []
        for i in range(m):
            a = 6*i
            if i<k:
                pins.extend([len(E),len(E)+1])
            E.extend((a+j,a+3+j,1) for j in range(3))
            for z in [a,a+3]:
                E.extend((z+j,z+(j+1)%3,0) for j in range(3))
            if i:
                E.extend((a-6+j,a+j,0) for j in (3,4))
        src = Exact(6*m,E)
        t = m+2*k
        assert src.pm(src.full)==set(range(m,3*m+1,2))
        assert min(src.costs(set(range(src.n))-{x for i in pins for x in E[i][:2]}))+2*k==t
        for u,v,w in E:
            S = src.pm(src.full^(1<<u)^(1<<v))
            assert S and min(S)+w<t<max(S)+w
        if k==1:
            solver = Many(src.n,E)
            T = solver.tail(solver.V,k)
            assert {s for s in T if T[s] is not None}=={4,6,10,12}
            for s in (4,6,10,12):
                src.check(T[s],s,set(range(src.n)))
    print('connected prisms',4)


def path(k):
    n = 2*k+1
    return n,[(v,v+1,0) for v in range(2*k)],[(0,)]+[()]*(2*k)


def trace(fn):
    try:
        fn()
    except RecursionError as exc:
        tb = exc.__traceback__
        names = []
        while tb is not None:
            names.append(tb.tb_frame.f_code.co_name)
            tb = tb.tb_next
        assert names.count('partial')>3, names
        return names.count('partial')
    raise AssertionError('expected a recursion limit')


def stack():
    saved = sys.getrecursionlimit()
    if 100 <= saved <= 1500:
        n,E,L = path(saved)
        solver = Many(n,E)
        F = frozenset(range(2,n,2))
        count = trace(lambda:next(solver.partial(solver.V-{0},F,frozenset())))
        print('partial at native limit',saved,n,count)
    n,E,L = path(70)
    assert spectrum(n,E,L)=={0:(0,0,frozenset(range(1,n-1,2)))}
    try:
        sys.setrecursionlimit(64)
        count = trace(lambda:spectrum(n,E,L))
    finally:
        sys.setrecursionlimit(saved)
    print('spectrum normal ok, limit 64 recurses',n,count)


if __name__=='__main__':
    micro()
    distance()
    prisms()
    stack()
