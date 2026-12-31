"""Independent integer checks for review 285, no mainline code."""
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter


def bits(S):
    while S:
        i=S&-S
        yield i
        S^=i


def subsets(S):
    T=S
    while True:
        yield T
        if not T:return
        T=(T-1)&S


def matchings(V):
    if not V:
        yield ()
        return
    i=V&-V
    for j in bits(V^i):
        for rest in matchings(V^i^j):
            yield (i|j,)+rest


def example(b):
    h=b+1
    n=b*h
    N=n+b
    P=[(v+1)%n for v in range(n)]+list(range(n,N))
    pi=[0 if j==b-1 else 1+(n-b+j)%(b-1) for j in [(i+1)%b for i in range(b)]]
    Q=[v+b for v in range(n)]+pi
    assert sorted(P)==sorted(Q)==list(range(N))
    inv=[P.index(i) for i in range(N)]
    A=set()
    v=0
    while v not in A:
        A.add(v)
        v=inv[Q[v]]
    assert v==0 and len(A)==N
    assert all(i!=P[i] and i!=Q[i] and P[i]!=Q[i] for i in range(n))
    assert [(i,j) for perm in (P,Q) for i,j in enumerate(perm[:n]) if j<i]==[(n-1,0)]
    # On U the internal D-edges form b paths. Along each, the P
    # matching gives adjacent pairs. A cost-one parallel P wrap
    # of label zero therefore gives a feasible merge tree.
    graphs=[set() for _ in range(2*n)]
    for perm in [P,Q]:
        for i,j in enumerate(perm[:n]):
            if j<n:
                graphs[i].add(n+j)
                graphs[n+j].add(i)
    seen=set()
    paths=0
    for start in range(2*n):
        if len(graphs[start])!=1 or start in seen:continue
        v=start
        path=[]
        while v not in seen:
            path.append(v)
            seen.add(v)
            out=graphs[v]-seen
            if not out:break
            v,=out
        assert len(path)%2==0
        for a,c in zip(path[::2],path[1::2]):
            assert P[min(a,c)]+n==max(a,c)
        paths+=1
    assert paths==b and len(seen)==2*n
    if b<=4:
        # Count PM's of the induced internal graph exactly by the used columns.
        @lru_cache(None)
        def count(used):
            i=used.bit_count()
            if i==n:return (1,0)
            a=c=0
            for j in (i,P[i],Q[i]):
                if j>=n or used>>j&1: continue
                x,y=count(used|(1<<j))
                if i==n-1 and j==0:x,y=y,x
                a+=x
                c+=y
            return a,c
        pm=count(0)
        assert pm[0]==1
        # δ_D: horizontal cycle rotation, and vertical arcs to outside or from outside.
        V=(1<<n)-1
        top=(1<<b)-1
        def boundary(T):
            X=(T>>1)|((T&1)<<(n-1))
            return (T^X).bit_count()+(T^(T>>b)).bit_count()+(T&top).bit_count()
        assert boundary(V)==2*b
        margin=2*n
        for T in range(1,1<<(n-1)):
            d=max(boundary(T),boundary(V^T))-2*b
            assert d>0
            margin=min(margin,d)
        assert boundary(1)==4
        print('counterexample B, physical vertices, internal PM counts, splits, min excess',
              2*b,2*N,pm,(1<<(n-1))-1,margin)


def cut_checks(n):
    V=(1<<n)-1
    M=tuple(3<<(2*i) for i in range(n//2))
    PM=list(matchings(V))
    groups=[]
    for flags in product((0,1,2),repeat=n//2):
        L=sum(e for f,e in zip(flags,M) if f==1)
        T=sum(e for f,e in zip(flags,M) if f==2)
        if L and T and L<T: groups.append((L,T))
    counter=Counter()
    covers=set()
    for P,Q in combinations_with_replacement(PM,2):
        edge=tuple(sorted(P+Q+M))
        if edge in covers:continue
        covers.add(edge)
        adj={i:0 for i in bits(V)}
        for e in edge:
            i,j=bits(e)
            adj[i]|=j
            adj[j]|=i

        @lru_cache(None)
        def rank(R,C):
            # Rank of a generic Tutte submatrix via expansion on a
            # unilateral row or a principal maximum matching.
            if not R or not C:return 0
            if R==C:
                i=R&-R
                return max([rank(R^i,R^i)]+[2+rank(R^i^j,R^i^j) for j in bits(adj[i]&R)])
            if not R&~C:return rank(C,R)
            i=(R&~C)&-(R&~C)
            return max([rank(R^i,C)]+[1+rank(R^i,C^j) for j in bits(C&adj[i])])

        @lru_cache(None)
        def cut(Y):
            return sum(bool(Y&e) and e&Y!=e for e in edge)

        tight=any(cut(Y)==3 for Y in subsets(V) if Y.bit_count()==3)
        counter['covers']+=1
        counter['tight']+=int(tight)
        for L0,T0 in groups:
            for L,T in [(L0,T0),(T0,L0)]:
                U=V^(L|T)
                r=rank(L|U,T|U)-U.bit_count()
                assert any((L&~Y).bit_count()<=r and cut(Y)<=3*r for Y in subsets(V^T))
                counter['cuts']+=1
                counter['low']+=int(r<min(L.bit_count(),T.bit_count()))
                counter['positive_low']+=int(0<r<min(L.bit_count(),T.bit_count()))
        rank.cache_clear()
        cut.cache_clear()
    print('physical cut checks',n,dict(counter))


if __name__=='__main__':
    for b in range(2,32):example(b)
    for n in (6,8):cut_checks(n)

