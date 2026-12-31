"""Independent physical PM and red induced matching checks for round 130."""
from itertools import combinations
from collections import Counter, defaultdict

def e(a,b): return tuple(sorted((a,b)))
def pm(n,red,blue):
    inc=[[] for _ in range(n)]
    for c,E in enumerate((blue,red)):
        for a,b in E:
            assert 0<=a<b<n
            inc[a].append((b,c));inc[b].append((a,c))
    def walk(U,F):
        if not U:
            yield frozenset(F);return
        v=min(U,key=lambda x:len(inc[x]))
        for j,c in inc[v]:
            if j in U:yield from walk(U-{v,j},F+[(e(v,j),c)])
    yield from walk(set(range(n)),[])
def induced(red):
    # Clique on pairwise compatible red edges; true max, not a greedy lower bound.
    def extend(L):
        best=0
        while len(L)>best:
            a=L.pop()
            W=[b for b in L if not set(a)&set(b) and
               all(e(u,v) not in red for u in a for v in b)]
            best=max(best,1+extend(W))
        return best
    return extend(sorted(red))
def covered(n,red,blue):
    assert red.isdisjoint(blue)
    used=set();T=defaultdict(list)
    for F in pm(n,red,blue):
        used.update(x for x,c in F)
        R=frozenset(x for x,c in F if c)
        T[len(R)].append(R)
    return T,used
def badgap(sizes):
    n=sum(sizes)
    red=set(combinations(range(n),2))
    blue=set();i=0
    for a in sizes:
        for j in range(a):
            red.add((i+j,n+i+j))
            blue.add((i+(j+1)%a,n+i+j))
        i+=a
    return 2*n,red,blue
def useful(k):
    # Identity edges become blue paths a_i-P_i-Q_i-b_i.
    n=2*k+1
    red={(i,n+j) for i in range(n) for j in range(n)
         if (i+j)%2==1 and j<=i+1}
    red.add((n-1,n))
    blue=set()
    for i in range(n):
        t=[i,2*n+i,3*n+i,n+i]
        blue.update(e(a,b) for a,b in zip(t,t[1:]))
    return 4*n,red,blue
def test():
    for k in range(2,13):
        for sizes in [(k,),(k,k+1)]:
            n,R,B=badgap(sizes)
            T,used=covered(n,R,B)
            assert induced(R)==1
            assert used==(R|B)-set(combinations(range(n//2),2))
            assert set(T)==({0,k} if len(sizes)==1 else {0,k,k+1,2*k+1})
            assert all(len(x)==1 for x in T.values())
            if len(sizes)==2:assert len(T[k][0]^T[k+1][0])==2*k+1
    print('split red graphs: k=2..12 OK')
    for k in range(1,8):
        n=2*k+1
        N,R,B=useful(k)
        assert induced(R)==2
        T,used=covered(N,R,B)
        assert R|B==used
        assert set(T)==set(range(0,n,2))|{n}
        assert len(T[n])==1
        A=frozenset((i,n+(i^1)) for i in range(n-1))
        assert A in T[n-1]
        assert len(A^T[n][0])==n==N//4
        print('covered bipartite',N,'PM count',sum(map(len,T.values())),'distance',n)
if __name__=='__main__':test()

