"""Independent integer certificates for round 43. Edges use zero-based IDs."""
from itertools import combinations
from math import gcd

def matchings(n,E):
    inc=[[] for _ in range(n)]
    for j,(x,y) in enumerate(E):
        if x!=y:
            inc[x].append((j,y))
            inc[y].append((j,x))
    def rec(U):
        if not U:
            yield 0
            return
        i=(U&-U).bit_length()-1
        for j,y in inc[i]:
            if U>>y&1:
                for s in rec(U^(1<<i)^(1<<y)):yield s|(1<<j)
    return sorted(rec((1<<n)-1))

def ids(s):return tuple(i for i in range(s.bit_length()) if s>>i&1)
def bits(V):return sum(1<<i for i in V)
def cut(E,S):return sum(1<<i for i,(x,y) in enumerate(E) if ((S>>x)^(S>>y))&1)
def cross(M,C):return (M&C).bit_count()
def shores(n):
    # 0 outside the shore. One mask per nontrivial odd bipartition.
    return [S for S in range(2,1<<n,2) if S.bit_count()%2 and 3<=S.bit_count()<=n-3]
def union(V):
    r=0
    for v in V:r|=v
    return r
def rank(rows):
    piv={}
    for r in rows:
        a=list(r)
        for j,t in enumerate(a):
            if not t:continue
            if j not in piv:
                piv[j]=a
                break
            b=piv[j]
            a[:]=[b[j]*x-t*y for x,y in zip(a,b)]
            d=gcd(*a)
            if d>1:a[:]=[x//d for x in a]
    return len(piv)
def irank(M,m):
    return rank([[s>>i&1 for i in range(m)] for s in M])
def normalize(n,S):return S if not S&1 else ((1<<n)-1)^S
def tight(n,E,Ms):
    return {s for s in shores(n) if all(cross(M,cut(E,s))==1 for M in Ms)}

PET=[(i,(i+1)%5) for i in range(5)]+[(i+5,5+(i+2)%5) for i in range(5)]+[(i,i+5) for i in range(5)]
EXP=[(0,1),(1,2),(2,3),(3,4),(4,10),(5,7),(6,8),(7,9),(8,5),(9,6),(11,5),(1,6),(2,7),(3,8),(4,9),(0,10),(10,11),(11,0)]
EIGHT=[(0,1),(0,2),(1,2),(0,3),(0,4),(3,4),(5,6),(6,7),(7,5),(0,5),(1,6),(2,7),(3,6),(4,7)]

def expanded():
    E=EXP
    P=matchings(12,E)
    T=bits((0,10,11));Q=bits(range(5,10))
    ct,cq=cut(E,T),cut(E,Q)
    assert ids(ct)==(0,4,10) and ids(cq)==(10,11,12,13,14)
    def st(M):return ((cross(M,ct)-1)//2,(cross(M,cq)-1)//2)
    def label(M):return cross(M,bits(range(5,10)))%2
    binary=bits([0,4,10,11,12,13,14,15])
    for M in sorted(P,key=st):
        print('12',ids(M),st(M),label(M),cross(M,ct),cross(M,binary))
    F=[M for M in P if st(M)==(0,0)]
    assert len(P)==8 and len(F)==5 and union(F)==(1<<18)-1
    assert all(not label(M) for M in F)
    A,B,C=([M for M in P if st(M)==t][0] for t in [(1,0),(0,2),(1,1)])
    assert [label(M) for M in (A,B,C)]==[0,0,1]
    assert all(cross(m,binary)==2 for m in F)
    assert [cross(m,binary) for m in (A,B,C)]==[3,6,5]
    assert all(cross(m,binary)==2+st(m)[0]+2*st(m)[1] for m in P)
    alternate=bits([5,6,7,8,9])^bits([15,16,17])^cut(E,1<<0)
    assert all(not cross(m,alternate)%2 for m in F+[B,C]) and cross(A,alternate)%2
    assert tight(12,E,P)==set() and tight(12,E,F)=={normalize(12,T),Q}
    assert tight(12,E,F+[A])=={Q} and tight(12,E,F+[B])=={normalize(12,T)}
    assert [irank(X,18)-1 for X in [F,F+[A],F+[B],P]]==[4,5,5,6]
    assert irank(F+[A,B,C],18)==7
    assert [(0 if a in (10,11) else a,0 if b in (10,11) else b) for a,b in E[:15]]==PET
    # Two disjoint odd cycles give a fractional vertex of the degree polytope.
    Y=bits([15,16,17,1,2,3,14,7,5,8,6,11])
    D=[cut(E,1<<i)&Y for i in range(12)]
    assert all(m.bit_count()==2 for m in D) and irank(D,18)==12
    assert [s for s in shores(12) if cross(Y,cut(E,s))<2]==[normalize(12,T)]
    print('12 dimensions 4,5,5,6; unique violated cut',ids(T),'half-support',ids(Y))

def eight():
    P=matchings(8,EIGHT)
    a,b,u=map(bits,[(0,1,2),(0,3,4),(5,6,7)])
    A,B,U=[cut(EIGHT,s) for s in (a,b,u)]
    F=[M for M in P if cross(M,U)==1]
    assert len(F)==5 and len(P)==7 and union(F)==(1<<14)-1
    assert irank(P,14)==7 and irank(F,14)==5
    assert tight(8,EIGHT,F)=={normalize(8,x) for x in [a,b,u]}
    assert sorted(tuple((cross(M,c)-1)//2 for c in (A,B,U)) for M in P)==[(0,0,0)]*5+[(0,1,1),(1,0,1)]
    print('8 nonminimum',[(ids(M),tuple((cross(M,c)-1)//2 for c in (A,B,U))) for M in P if M not in F])

def petersen():
    P=matchings(10,PET)
    assert len(P)==6 and not tight(10,PET,P) and irank(P,15)==6
    assert all(sum((m>>e)&1 for m in P)==2 for e in range(15))
    # all-ones minus twice a matching, degree 1. Its outer pentagon sum is odd.
    R=[1-2*(P[0]>>i&1) for i in range(15)]
    assert sum(R[:5])%2 and all(cross(m,31)%2==0 for m in P)
    assert all(sum(R[i] for i,e in enumerate(PET) if j in e)==1 for j in range(10))
    print('Petersen integer degree-one point',R)
def unsupported():
    E=list(combinations(range(6),2))
    def matching(pairs):
        M=bits(E.index(e) for e in pairs)
        assert M in matchings(6,E)
        return M
    X=matching([(0,5),(1,2),(3,4)])
    Z=matching([(0,3),(1,4),(2,5)])
    S,T=bits([0,1,2]),bits([0,3,4])
    assert [cross(X,cut(E,A)) for A in (S,T)]==[1,1]
    assert [cross(Z,cut(E,A)) for A in (S,T,S&T,S|T)]==[3,1,1,1]
    print('zero-support failure on K6 confirmed')

if __name__=='__main__':
    unsupported()
    expanded()
    eight()
    petersen()
