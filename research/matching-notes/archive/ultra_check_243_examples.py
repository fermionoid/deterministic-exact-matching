"""Recompute PM counts per residue from physical graphs for the two local stress tests."""
from itertools import combinations
from functools import lru_cache

def counter(n,edges):
    g=[[] for _ in range(n)]
    for u,v,a in edges:
        g[u].append((v,a))
        g[v].append((u,a))
    @lru_cache(None)
    def f(mask):
        if not mask:return (1,0,0)
        v=(mask&-mask).bit_length()-1
        c=[0]*3
        for u,a in g[v]:
            if mask>>u&1:
                for i,x in enumerate(f(mask^(1<<v)^(1<<u))):c[(i+a)%3]+=x
        return tuple(c)
    return lambda V:f(sum(1<<v for v in V))

def first():
    # 0,1,2 on the left, 3,4,5 on the right.
    E=[(i,3+j,(i*i-i*j)%3) for i in range(3) for j in range(3)]
    g=counter(6,E)
    assert g(range(6))==(3,3,0)
    for i in range(3):
        assert g(set(range(6))-{i,3+i})==(1,1,0)
    assert g([0,3])==(1,0,0)
    E=[(i,j,c) for i,j,c in E if (i,j) not in [(1,4),(2,5)]]
    g=counter(6,E)
    X=[1,5];Y=[4,2]
    f=lambda S:g([0,3]+list(S))
    assert f(X)==f(Y)==(0,1,1)
    for i in range(2):
        assert f([X[i],Y[i]])==(0,1,0)
        assert f([X[i],Y[1-i]])==(0,0,0)
    print('K33',f(X),f(Y),f(X+Y))
def second():
    X=list(range(2,6));Y=list(range(6,10))
    E=[(0,1,0)]+[(u,v,0) for u in (0,1) for v in Y]
    E+=[(u,v,1) for u,v in combinations(X,2)]+[(u,v,0) for u,v in zip(X,Y)]
    g=counter(10,E)
    f=lambda S:g([0,1]+list(S))
    for P in combinations(X,2):assert f(P)==(0,1,0)
    for Q in combinations(Y,2):assert f(Q)==(2,0,0)
    assert f(X)==(0,0,3) and f(Y)==(0,0,0)
    for k in range(5):
        for I in combinations(range(4),k):
            assert not f([X[i] for i in I]+[Y[i] for i in I])[2]
    print('no_Y4',f(X),f(Y),f(X+Y))
first()
second()

def third():
    # 0=a,1=b,2=c,3=d. X=4,5 and Y=6,7.
    E=[(0,1,0),(2,3,0),(0,2,2),(1,3,1),(4,1,0),(5,3,0),(6,3,1),(7,1,1)]
    g=counter(8,E)
    f=lambda S:g([0,1,2,3]+list(S))
    assert f([])==(2,0,0)
    assert f([4,6])==f([5,7])==(1,0,0)
    assert f([4,7])==f([5,6])==(0,0,0)
    assert f([4,5])==(0,0,1) and f([6,7])==(0,1,0)
    assert f([4,5,6,7])==(0,0,0)
    print('common_edge',f([4,5]),f([6,7]))
third()
