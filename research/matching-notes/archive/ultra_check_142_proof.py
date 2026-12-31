"""Exact finite certificates for the extension to internal points.
No imports from the main line or the heuristic search.
"""
from itertools import product, combinations
from collections import Counter

def edge(x,y):return tuple(sorted((x,y)))

def instance(extra=False):
    ring=list(range(12))+[18,19]
    if extra:ring[4:4]=[20,21,22,23]
    X={edge(ring[j],ring[(j+1)%len(ring)]) for j in range(1,len(ring),2)}
    F={(12,13),(14,15),(16,17)}
    Y={edge(ring[j],ring[j+1]) for j in range(0,len(ring),2)}
    D={e:(0,0) for e in X|Y|F}
    D[18,19]=(9,1)
    paths=[
        [(0,14,-8,0),(2,15,1,0),(1,12,5,0),(3,13,1,1)],
        [(4,13,5,1),(6,12,0,1),(5,16,-7,0),(7,17,1,1)],
        [(8,17,8,0),(10,16,0,1),(9,15,0,1),(11,14,-9,1)]]
    for path in paths:
        for a,b,w,s in path:D[edge(a,b)]=(w,s)
    if extra:D.update({(0,22):(50,0),(3,21):(-100,0),(20,23):(200,0)})
    blocks=[[0,1,2,3],[4,5,6,7],[8,9,10,11]]
    if extra:blocks[1]=[20,21,22,23]+blocks[1]
    return X|F,Y|F,F,D,blocks,paths

def enum(D,V):
    if not V:yield frozenset();return
    a=min(V,key=lambda x:sum(edge(x,y) in D for y in V))
    for b in V:
        e=edge(a,b)
        if e in D:
            for M in enum(D,V-{a,b}):yield M|{e}

def support(M):
    return {x for e in M for x in e}

def check(extra):
    X,Y,F,D,I,P=instance(extra)
    O=support(F)
    price=lambda M:sum(D[e][0] for e in M)
    tag=lambda M:sum(D[e][1] for e in M)%2
    V=support(X)
    allM=list(enum(D,V))
    assert len(allM)==len(set(allM))
    assert price(X)==0 and tag(X)==0 and [M for M in allM if price(M)<=0]==[X]
    assert price(Y)==9 and tag(Y)==1 and [M for M in allM if tag(M) and price(M)<=9]==[Y]
    def H(u,v,allowed,s):
        return min((price(M) for M in enum(D,O|{u,v}|allowed) if tag(M)==s),default=None)
    interiors=[set(B[1:-1]) for B in I]
    for i,(B,path) in enumerate(zip(I,P)):
        u,v=B[0],B[-1]
        used={edge(a,b) for a,b,w,s in path}
        rest={e for e in F if not support(used).intersection(e)}
        if extra and i==1:rest.update([(20,21),(22,23)])
        Q=used|rest
        assert Q in list(enum(D,O|set(B)))
        assert price(Q)==-1 and tag(Q)==1
        assert H(u,v,interiors[i],1)==-1
        assert min((price(M) for M in enum(D,O|set(B))),default=None)==-1
        print('block',i+1,'outside only',[H(u,v,set(),s) for s in (0,1)])
    if not extra:
        for B in I:
            for u,v in zip(B[::2],B[1::2]):
                assert [H(u,v,set(),s) for s in (0,1)]==[0,None]
        for i,j in combinations(range(3),2):
            K=interiors[i]|interiors[j]
            L=I[i][0];R=I[j][-1]
            print('upper',i+1,j+1,[H(L,R,K,s) for s in (0,1)])
        for K in (interiors[0]|interiors[2],set.union(*interiors)):
            assert H(0,8,K,0)==0
        assert H(7,11,interiors[1]|interiors[2],0)==-8
        assert H(0,7,interiors[0]|interiors[1],1) is None
        assert H(0,7,set.union(*interiors),1)==-7
    else:
        assert H(0,3,set.union(*interiors),0)==-50
        assert any({(0,22),(3,21),(20,23)}<=M for M in allM)
        assert min(price(M) for M in allM if any(e in M for e in [(0,22),(3,21),(20,23)]))>9
    print('vertices, edges, PM, hist',len(V),len(D),len(allM),sorted(Counter((tag(M),price(M)) for M in allM).items()))

if __name__=='__main__':
    check(False)
    check(True)

