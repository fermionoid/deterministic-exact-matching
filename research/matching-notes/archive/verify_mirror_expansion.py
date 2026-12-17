"""Small independent checks for mirror_expansion.py. Add --full for more."""
from collections import Counter
from itertools import combinations,product
from random import Random
import sys
import mirror_expansion as alg


def matchings(n,E):
    adj = [[] for _ in range(n)]
    for e,(u,v,w) in enumerate(E):
        if u!=v:
            adj[u].append((v,e))
            adj[v].append((u,e))
    def rec(free):
        if not free:
            yield ()
            return
        u = min(free)
        for v,e in adj[u]:
            if v in free:
                for tail in rec(free-{u,v}):
                    yield (e,)+tail
    return {tuple(sorted(M)):sum(E[e][2] for e in M)
            for M in rec(set(range(n)))}


def verify(n,E,count,targets=None):
    ans = matchings(n,E)
    if targets is None:
        targets = range(-1,n//2+2)
    support = set(ans.values())
    st = {}
    count['graphs'] += 1
    for t in targets:
        got = alg.solve(n,E,t,st)
        assert (got is not None)==(t in support),(n,E,t,support,got,st)
        if got is not None:
            assert ans[got]==t
            count['witnesses'] += 1
        count['targets'] += 1
        count[st['method']] += 1
    return ans


def test_cubic(n,E,ans,count,rng):
    k = n//2
    X,Y = alg._mono(n,E),alg._mono(n,[(u,v,1-w) for u,v,w in E])
    assert X is not None and Y is not None
    assert alg._order(n,E)[1]==0
    assert alg._order(n,[(u,v,1-w) for u,v,w in E])[1]==0
    chain = list(alg._chain(n,E,X,Y,k))
    assert chain[0]==tuple(sorted(X)) and chain[-1]==tuple(sorted(Y))
    assert all(M in ans for M in chain)
    count['chain terms'] += len(chain)
    # Enumerate every eligible one-cycle improvement instead of tracing walks.
    R = rng.choice([1,2,3])
    Z = rng.choice(list(ans))
    blocked = alg._points(E,set(X)-set(Z))
    items = alg.reserve(n,E,X,blocked,R)
    occupied = set(blocked)
    freq = Counter()
    for h,C in items:
        V = alg._points(E,C)
        assert len(V)==2*len(C) and not occupied&V and 0<h<=len(C)<=R
        M = tuple(sorted(C+tuple(e for e in X if E[e][0] not in V)))
        assert ans[M]==h
        occupied.update(V)
        freq[h] += 1
        count['reserved cycles'] += 1
    generated = {0}
    for h,m in freq.items():
        assert m<=R
        if m==R:
            for t in range(h,R+1):
                if t-h in generated:
                    generated.add(t)
    for M,w in ans.items():
        F = set(X)-set(M)
        if len(F)<=R and not occupied&alg._points(E,F):
            assert w in generated,(X,M,items,R,generated)
    # Directly test that no remaining set violates either cut inequality.
    a = rng.randrange(1,6)
    U = alg.prune(n,E,X,occupied,a)
    J,_ = alg._mate(n,E,X)
    assert {J[u] for u in U}==U and not U&occupied
    if len(U)<=10:
        arcs = [(u,J[v]) for x,y,w in E for u,v in ((x,y),(y,x))]
        for sign in (1,-1):
            for k1 in range(1,len(U)+1):
                for subset in combinations(U,k1):
                    I = set(subset)
                    outside = inside = 0
                    for u,v in arcs:
                        if u in I and v not in I:
                            if v in U:
                                inside += 1
                            else:
                                outside += 1
                    assert a*outside<=len(I)+a*a*inside
            arcs = [(v,u) for u,v in arcs]
        count['pruning'] += 1
    # With no reserve the direct _combine result must match the union of
    # exact radius-R neighborhoods of the rounded chain it generates.
    direct = list(alg._chain(n,E,X,Y,R))
    expected = {w for M,w in ans.items() if any(len(set(Q)-set(M))<=R
                                               for Q in direct)}
    for r in range(k+1):
        st = {'pruned':0}
        got = alg._combine(n,E,X,Y,X,[],r,R,a,st)
        assert (got is not None)==(r in expected),(n,E,R,r,got,expected)
        if got is not None:
            assert ans[tuple(sorted(got))]==r
            count['unit '+st['method']] += 1
        count['neighborhoods'] += 1


def cubic(n,rng):
    vertices = list(range(n))
    rng.shuffle(vertices)
    E = [(i,(i+1)%n,i%2) for i in range(n)]
    E.extend((vertices[i],vertices[i+1],1) for i in range(0,n,2))
    rng.shuffle(E)
    return E


def main(full):
    rng = Random(171205)
    cnt = Counter()
    for n in (0,1,2,3,4):
        for types in product(range(4),repeat=n*(n-1)//2):
            E = [(u,v,w) for (u,v),a in zip(combinations(range(n),2),types)
                 for w in (0,1) if a&(1<<w)]
            verify(n,E,cnt)
    for n in (6,8,10):
        for _ in range(175 if full else 15):
            E = [(rng.randrange(n),rng.randrange(n),rng.randrange(2))
                 for i in range(rng.randrange(n//2,2*n+1))]
            verify(n,E,cnt)
    for n in (4,6,8,10,12,14):
        for _ in range(48 if full else 4):
            E = cubic(n,rng)
            ans = verify(n,E,cnt,range(n//2+1))
            test_cubic(n,E,ans,cnt,rng)
    for args in ((-1,[],0),(2,[(1,2,0)],0),(2,[(0,1,3)],1),(4,[],1.5)):
        try:
            alg.solve(*args)
        except ValueError:
            cnt['bad input'] += 1
        else:
            raise AssertionError(args)
    print(dict(cnt))


if __name__=='__main__':
    main('--full' in sys.argv)
