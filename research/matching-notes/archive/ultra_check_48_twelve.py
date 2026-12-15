"""Round 48: independent integer check of the printed 12-vertex instance."""
from itertools import combinations
E=[(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(6,8),(7,9),(8,5),(9,6),
   (0,5),(1,6),(2,7),(3,8),(4,9),(10,11),(0,10),(2,10),(1,11),(3,11)]
# Each character is an edge ID 0..9,a..j. Price and label in the last tuple.
data=[('0256ef',0,0),('0389cf',0,0),('056ehj',1,0),('1459df',0,0),
      ('2478bf',0,0),('478bhj',1,0),('459dhi',0,0),('1367af',0,0),
      ('abcdef',0,0),('367ahi',0,0),('156egj',2,0),('8bcegj',2,1),
      ('256egi',1,0),('389cgi',1,0)]
P=[frozenset(int(x,20) for x in s) for s,_,_ in data]
def row(T):return tuple(int(i in T) for i in range(20))
def price(v):return v[16]+v[19]
def label(v):return (sum(v[:5])+v[16]+v[17])%2
def add(*xs):return tuple(map(sum,zip(*xs)))
def R(*I):return add(*(row(P[i]) for i in I))
def minimal_face(b,r):
    V=set(range(12))
    keep={i for i,X in enumerate(P) if all(b[j] for j in X)}
    for k in (3,5,7,9):
        for y in combinations(range(1,12),k):
            D={j for j,(s,t) in enumerate(E) if (s in y)!=(t in y)}
            v=sum(b[j] for j in D)
            assert v>=r
            if v==r:keep={i for i in keep if len(P[i]&D)==1}
    return sorted(keep)
def run():
    real={frozenset(q) for q in combinations(range(20),6) if len({x for i in q for x in E[i]})==12}
    assert len(real)==len(data) and set(P)==real
    assert [(price(row(M)),label(row(M))) for M in P]==[(w,t) for _,w,t in data]
    assert [j for j,M in enumerate(P) if label(row(M))]==[11]
    missing=set(range(20))-set().union(*(M for M in P if not price(row(M))))
    assert missing=={16,19}
    I=[0,1,3,4,7,8]
    V=(1,)*15+(3,0,0,0,0)
    assert add(V,V)==R(*I)
    assert R(12,2,3)==R(0,6,10)
    assert add(V,R(10))==R(11,0,3,7)
    for i,j in combinations(I,2):
        assert 15 in P[i]&P[j] and len(P[i]&P[j])==2
        D=P[i]^P[j]
        U={x for a in D for x in E[a]}
        T={min(U)}
        for _ in U:
            for a in D:
                if T.intersection(E[a]):T.update(E[a])
        assert len(U)==8 and T==U and all(sum(x in E[a] for a in D)==2 for x in U)
    b,c=(add(V,R(i)) for i in (12,2))
    A,B,J=minimal_face(b,4),minimal_face(c,4),minimal_face(add(b,c),8)
    for d,K in [(b,A),(c,B)]:
        assert all(sum(d[t] for t,e in enumerate(E) if i in e)==4 for i in range(12))
        assert price(d)==label(d)==1 and set(I)<=set(K)
        assert not any(label(row(P[i])) for i in K)
    assert 11 in J and min(price(row(P[i])) for i in J if label(row(P[i])))==2
    print('actual rows',len(real),'uncovered',sorted(missing),'common 8-cycles',len(list(combinations(I,2))))
    print('b1',b,'b2',c,'faces',A,B,J)
if __name__=='__main__':run()
