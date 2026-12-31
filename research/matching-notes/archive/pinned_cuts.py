"""Exact checks of connected pin obstructions. No optimization packages."""
from itertools import combinations
from collections import Counter

def cycle(n):
    X=[(2*i,2*i+1) for i in range(n)]
    Y=[tuple(sorted((2*i+1,(2*i+2)%(2*n)))) for i in range(n)]
    return X,Y

def twelve():
    X,Y=cycle(6)
    E=X+Y+[(0,4),(2,6),(2,10),(4,8),(0,5),(1,8),(3,5),(7,9),(1,3),(3,9),(1,11)]
    W={e:t for e,t in zip(E,[0]*6+[4,6,1,0,4,0]+[9,4,1,0,0,0,6,6,6,0,0])}
    S={Y[-1],(0,4),(2,6),(2,10),(4,8),(1,8),(7,9),(3,9),(1,11)}
    return X,Y,W,S

def covers(n,E):
    T=[[] for _ in range(2*n)]
    for e in E:
        u,v=e
        assert 0<=u<v<2*n
        T[u].append(v)
    def visit(s):
        if s==0:
            yield frozenset()
            return
        i=(s&-s).bit_length()-1
        for j in T[i]:
            if (s>>j)&1:
                for M in visit(s^(1<<i)^(1<<j)):
                    yield M|{(i,j)}
    yield from visit((1<<(2*n))-1)

def components(X,M):
    r=set(X)^set(M)
    while r:
        L={r.pop()}
        S=set(next(iter(L)))
        while True:
            e=next((e for e in r if S.intersection(e)),None)
            if e is None:break
            L.add(e)
            S.update(e)
            r.remove(e)
        yield frozenset(L)

def check(gen,show=False):
    X,Y,W,S=gen()
    PM=list(covers(len(X),W))
    price=lambda M:sum(W[e] for e in M)
    parity=lambda M:len(S.intersection(M))%2
    assert [M for M in PM if price(M)<=price(X)]==[set(X)]
    assert parity(X)==0 and parity(Y)==1
    assert [M for M in PM if parity(M) and price(M)<=price(Y)]==[set(Y)]
    assert len(list(components(X,Y)))==1
    possible={}
    tested=Counter()
    for M in PM:
        if price(M)>=price(Y):continue
        for C in components(X,M):
            if C&set(Y):
                P=set(X)^C
                assert price(P)<=price(M)
                mask=tuple(i for i,e in enumerate(Y) if e in C)
                possible[mask]=min(possible.get(mask,(float('inf'),[])),(price(P),sorted(P-set(X)-set(Y))))
    best=[k for k in possible if not any(set(k)<set(l) for l in possible)]
    for r in range(1,len(Y)+1):
        bad=[s for s in combinations(range(len(Y)),r) if not any(set(s)<=set(k) for k in best)]
        tested[r]=len(bad)
        if bad:break
    if show:
        print('counts',len(PM),sorted(Counter((parity(P),price(P)) for P in PM).items()))
        for b in sorted(best):print(b,possible[b])
        print('first uncovered size',r,'number',len(bad),'sample',bad[:4])
    return r
if __name__=='__main__':
    result=check(twelve,True)
    assert result==3
