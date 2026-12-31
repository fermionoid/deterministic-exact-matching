"""Exact support tests using the characteristic-free rank formula, plus independent specialization."""
from itertools import combinations,product
from fractions import Fraction
from functools import lru_cache
def subsets(A):
    W=list(sorted(A))
    for i in range(len(A)+1):
        for T in combinations(W,i):yield frozenset(T)
def parts(P,G):
    W=set(P)
    while W:
        A={W.pop()}
        while True:
            Q=A|{v for u in A for v in G[u]&W}
            if Q==A:break
            W-=Q;A=Q
        yield frozenset(A)
def add(G,a,b):
    G.setdefault(a,set()).add(b);G.setdefault(b,set()).add(a)
def numerical(X,Y,G):
    # Lower bound by all variables = 1 over Q.
    base={}
    for i in sorted(X):
        w=[Fraction((1 if i<j else -1) if j in G[i] else 0) for j in sorted(Y)]
        for j in range(len(w)):
            z=w[j]
            if z==0:continue
            if j not in base:
                base[j]=[a/z for a in w];break
            w=[a-z*b for a,b in zip(w,base[j])]
    return len(base)
def check(S,F,B,E,expected):
    U=frozenset(x for e in F for x in e);R=frozenset(b for b,c in B)
    G={}
    for x,y in S+F+B+E:add(G,x,y)
    # Omitted columns for the B leaves are identically zero.
    Y=R|U
    @lru_cache(None)
    def exact(X):
        best=len(X)
        for P in subsets(X):
            Z=(set().union(*(G[v] for v in P))&Y)-P
            h=sum(A<=Y and len(A)%2 for A in parts(P,G))
            best=min(best,len(X-P)+len(P&Y)+len(Z)-h)
        return best
    def evaluate(I):
        L=frozenset(x for i in I for x in S[i])
        X=U|L;w=exact(X)
        assert w==numerical(X,Y,G)
        P=set(i for i in X if exact(X-{i})==w)
        Z=(set().union(*(G[v] for v in P))&Y)-P
        J=[A for A in parts(P,G) if A<=U]
        assert w-len(U)==len(L-P)+len(Z)-len(J)
        return w-len(U),P,Z,J
    I=frozenset(range(len(S)))
    r,P,Z,J=evaluate(I)
    excess=max(evaluate(T)[0]-len(T) for T in subsets(I))
    assert (r,P,Z,J,excess)==expected,(r,P,Z,J,excess)
    for a in J:
        print('r',r,'excess',excess,'P',sorted(P),'Z',sorted(Z),'J',sorted(a),
              'exits',sum((x in a)^(y in a) for x,y in F),
              'neighbours outside J and Z',sorted(set().union(*(G[v] for v in a))-a-Z))
    # Every perfect matching of the displayed local graph is the baseline.
    def pm(W):
        if not W:return 1
        i=min(W)
        return sum(pm(W-{i,j}) for j in W&G[i])
    assert pm(set(G))==1
def local():
    check([('x1','z1'),('x2','z2')],[('u','v')],[('r1','b1'),('r2','b2')],
          [('x1','v'),('u','z2'),('z1','r1'),('z2','r2')],
          (2,{'x1','x2','u'},{'v'},[frozenset({'u'})],0))
    S=[('x%d'%i,'y%d'%i) for i in range(3)]
    F=[('u%d'%i,'w%d'%i) for i in range(3)]
    B=[('r%d'%i,'b%d'%i) for i in range(6)]
    E=[('u0','u1'),('u0','u2'),('u1','u2')]
    for i in range(3):
        E+=[('x%d'%i,'w%d'%i),('w%d'%i,'r%d'%i),('y%d'%i,'r%d'%(i+3))]
    check(S,F,B,E,(5,{'x0','x1','x2','u0','u1','u2'},{'w0','w1','w2'},
                   [frozenset({'u0','u1','u2'})],2))
def gate(side,h):
    # Maximal graph on the residual parts under the proved incidence rules.
    # This includes every possible edge between retained outside vertices.
    inner={'a0','a1','o0','o1'}
    pair={'a0':'a1','o0':'o1'}
    A={'a0','a1'};O={'o0','o1'}
    D=set();J=[];ports=set()
    for i in range(h):
        L=['j%d%d'%(i,l) for l in range(3)];p='p%d'%i
        J.append(set(L));ports.add(p);D.update(L+[p])
        pair[L[0]]=p;pair[L[1]]=L[2]
    pair.update({v:k for k,v in pair.items()})
    X={'x','X'};Z={'z','Z'}
    if side==1:A|=X
    else:O|=X
    U=inner|D
    V=U|X|Z;G={i:set() for i in V}
    for L in [A|ports|Z,O|ports|Z]+[W|ports|Z for W in J]:
        for i,j in combinations(L,2):add(G,i,j)
    def walk(i,W,path):
        for v in G[i]-{pair.get(i)}:
            if v in W:yield from walk(pair[v],W-{v,pair[v]},path+[v,pair[v]])
            elif v in X|Z and v>path[0]:yield path+[v]
    count=0
    for u in X|Z:
        for P in walk(u,U,[u]):
            count+=1
            seen=set(P[1:-1])
            Xhits=len({P[0],P[-1]}&X)
            if Xhits==2:assert seen<= (A if side==1 else O)
            if seen&(O if side==1 else A):
                assert Xhits==0 and seen<=D|(O if side==1 else A)
    print('side',side,'odd remainders',h,'tested paths',count)
if __name__=='__main__':
    local()
    for side,h in product([1,2],range(4)):gate(side,h)

