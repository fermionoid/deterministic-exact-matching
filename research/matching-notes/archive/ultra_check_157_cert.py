"""Exact verification for the long-cycle examples. Python indices are 0-based."""
from collections import Counter
from itertools import combinations,product
from math import comb

def parity(A):
    rank={v:i for i,v in enumerate(sorted(A))}
    unseen=set(range(len(A)))
    c=1
    while unseen:
        j=next(iter(unseen));c=-c
        while j in unseen:
            unseen.remove(j);c=-c;j=rank[A[j]]
    return c

def result(P,X):
    X=sorted(X)
    A=[P[i]for i in X]
    if any(not x<=a<u for x,a,u in zip(X,sorted(A),X[1:]+[len(P)])):return None
    return sum(A)-sum(X),parity(A)
def permutation(Q):
    assert sorted(Q)==list(range(len(Q)))
    P=[-1]*len(Q)
    for i,j in zip(Q,Q[1:]+Q[:1]):P[i]=j
    return P
def long(P):
    x=0;seen=set()
    while x not in seen:seen.add(x);x=P[x]
    return x==0 and len(seen)==len(P)
def layer(P,t):
    return [(X,result(P,X))for X in combinations(range(len(P)),t) if result(P,X)!=None]
def test_short():
    P=[1,2,5,0,3,4]
    assert long(P)
    sol=layer(P,4)
    print("short cancellation",sol)
    assert len(sol)==2 and sorted(v for x,v in sol)==[(2,-1),(2,1)]
    for P,t,cert in [
        ([1,4,3,0,2],4,[([1],[2]),([1,3],[2,5]),([1,2,4],list(range(1,6)))]),
        ([1,4,0,6,5,3,2],4,[([1],[4]),([1,5],[4,6]),([2,4,7],[2,4,5,6,7])])]:
        assert long(P) and not layer(P,t)
        xor=0;rhs=0
        for X,Y in cert:
            assert len(X)==len(Y) or len(X)+len(Y)==2*t
            rhs^=int(len(X)!=len(Y))
            for Z in X,Y:
                assert result(P,[i-1 for i in Z])!=None
                xor^=sum(1<<(i-1) for i in Z)
        assert xor==0 and rhs==1
        print('short obstruction',[len(layer(P,i)) for i in range(len(P)+1)])

def cancellations(b):
    L=12*b+1
    Q=[];pieces=[];height=[]
    for j in range(b):
        h=len(Q)
        # natural positions dummy(1), cores 0..4, dummy(2..L-1), dummy(1), core 5, dummy(2..L-1)
        A=[h]+list(range(h+6,h+L+4))
        B=[h+L+4]+list(range(h+L+6,h+2*L+4))
        V=list(range(h+1,h+6))+[h+L+5]
        pieces.append(V)
        Q.extend([V[1],V[5],V[0],V[2]]+A+[V[3],V[4]]+B)
        height.extend([1]+[0]*5+list(range(2,L))+[1,0]+list(range(2,L)))
    return permutation(Q),height,L,pieces
def directed(P):
    m=len(P)
    return [[v,v+1] if v+1<m else [v] for v in P]
def flat_arcs(P,height,L):
    G=directed(P)
    assert long(P) and all(i not in G[i]for i in range(len(G)))
    U={}
    for i,row in enumerate(G):
        for v in row:
            s=(height[v]-height[i])%L
            assert s<=3
            if s==0:
                assert height[v]==height[i]==0
                U.setdefault(i,[]).append(v)
    return U
def packs(G,V):
    # Enumerate cycle covers on all subsets in a single core directly.
    for h in range(len(V)+1):
        for U in combinations(V,h):
            for W in product(*(G[i]for i in U)):
                if set(W)==set(U):yield U
def test_cancellation(b):
    P,H,L,C=cancellations(b)
    G=flat_arcs(P,H,L)
    assert len(P)==b*(24*b+6)
    D=[]
    for V in C:
        T=list(packs(G,V))
        assert sorted(map(len,T))==[0,2,2,4,4]
        U=[set(x) for x in T if len(x)==4]
        assert all(x<=set(V) for x in U)
        D.append(U)
    assert sum(map(len,G.values()))==b*8
    # Expand EACH optimum. Check interleaving and compute sign on retained positions.
    tot=Counter()
    for choices in product((0,1),repeat=b):
        omitted=set().union(*(z[c] for z,c in zip(D,choices)))
        x=set(range(len(P)))-omitted
        assert len(x)==len(P)-4*b
        ell,sign=result(P,x)
        assert ell==2*b
        tot[sign*(-1)**sum(choices)]+=1
    assert len(tot)==1
    print('b,m,d,ell,number of minima',b,len(P),4*b,2*b,2**b)
def test_gap(a):
    sizes=[2*a]*3+[3*a]*2+[a-1,a+1]
    n=sum(sizes);L=3*a+1
    Q=[];H=[];groups=[]
    for h in sizes:
        V=[];paths=[]
        for j in range(h):
            y=len(H)
            H.extend([1,0]+list(range(2,L)))
            V.append(y+1);paths.append([y]+list(range(y+2,y+L)))
        groups.append(set(V))
        for i in range(h):Q.extend([V[i]]+paths[(i+1)%h])
    P=permutation(Q)
    G=flat_arcs(P,H,L)
    assert len(P)==14*a*L
    for V in groups:
        i=min(V);U=set()
        while i not in U:
            U.add(i);assert len(G[i])==1;i=G[i][0]
        assert U==V
    assert len(G)==14*a
    counts=Counter()
    for c in product((0,1),repeat=7):
        D=set().union(*(U for v,U in zip(c,groups)if v))
        X=set(range(len(P)))-D
        assert result(P,X)!=None
        counts[len(D)]+=1
    assert not counts[a] and counts[a-1] and counts[a+1]
    print("growing gap a,m,t",a,len(P),len(P)-a)
if __name__=='__main__':
    test_short()
    for b in range(1,9):test_cancellation(b)
    for a in (3,4,5,7,13):test_gap(a)
