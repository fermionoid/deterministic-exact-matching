"""Round 48: direct enumeration on the expanded graphs. Integer and modular checks."""
from collections import Counter
from itertools import combinations, product
from math import comb
import sys

def rank_lower(rows,m):
    # A nonzero minor modulo 1009 is also nonzero over Q.
    p=1009
    d={}
    for S in rows:
        x=[int(e in S) for e in range(m)]
        for i in range(m):
            if x[i]==0:continue
            if i not in d:
                z=pow(x[i],-1,p)
                d[i]=[(a*z)%p for a in x]
                break
            t=x[i]
            for j in range(i,m):x[j]=(x[j]-t*d[i][j])%p
    return len(d)
def run(l):
    assert l>=3
    layers=[list('abc')]+[[str(k)+'x',str(k)+'y'] for k in range(1,l)]+[list('def')]
    vertices=list('12346789')+sum(layers,[])
    n=len(vertices)
    assert n==2*l+12
    edge={}
    E=[]
    def new(x,y):
        assert x!=y and (x,y) not in edge
        i=len(E)
        E.append((x,y))
        edge[x,y]=edge[y,x]=i
        return i
    for e in 'a1 12 23 34 4b d7 68 79 8e 96 16 27 38 49'.split():new(*e)
    L=[{new(x,y) for x,y in combinations(B,2)} for B in layers]
    H=[{new(x,y) for x,y in product(B,C)} for B,C in zip(layers,layers[1:])]
    m=len(E)
    assert m==5*l+23
    inc={x:[] for x in vertices}
    for i,(x,y) in enumerate(E):
        inc[x].append((i,y))
        inc[y].append((i,x))
    def match(S):
        if not S:
            yield frozenset()
            return
        x=min(S,key=lambda v:len(inc[v]))
        for e,y in inc[x]:
            if y in S:
                for T in match(S-{x,y}):yield T|{e}
    PM=set(match(frozenset(vertices)))
    def iv(S):return tuple(int(i in S) for i in range(m))
    def lin(*terms):return tuple(map(sum,zip(*(tuple(t*a for a in v) for t,v in terms))))
    def sumrows(R):
        d=[0]*m
        for S in R:
            for j in S:d[j]+=1
        return tuple(d)
    def parity(b):return sum(b[:5])%2
    cuts=[]
    for i in range(1,l+1):
        for shore in (sum(layers[:i],[]),sum(layers[i:],[])):
            assert len(shore)%2==1
            cuts.append({t for t,(x,y) in enumerate(E) if (x in shore)^(y in shore)})
    # Cost times two. Charge constants against the degree at 1.
    price=[sum(j in D for D in cuts)-2*l*int('1' in E[j]) for j in range(m)]
    def cp(b):return sum(x*y for x,y in zip(b,price))
    A=set()
    hist=Counter()
    for S in PM:
        u=len(S&{0,4})
        v=len(S&{5,8})
        h=[len(S&D) for D in H]
        c=cp(iv(S))
        assert c==l*(u+v-2)+2*sum(h) and c>=0 and c%2==0
        assert [len(S&D) for D in cuts]==[a+t for t in h for a in (u,v)]
        hist[c//2,parity(iv(S))]+=1
        if not c:A.add(S)
    z=2**(l-1)
    pred=Counter({(0,0):18*z,(l,0):6*z,(l,1):6*z,(2*l,1):z})
    for t in range((l+1)//2+1):pred[2*t,0]+=4*comb(l+1-t,t)*2**t
    assert hist==pred,(l,hist,pred)
    assert len(A)==9*2**l+4 and set().union(*A)==set(range(m))
    assert rank_lower(A,m)==m-n-l
    r=len(A)+4
    Z=sumrows(A)
    # Lift a fixed set of six rows with identical through choices.
    route={edge[x[-1],y[0] if len(y)==2 else y[-1]] for x,y in zip(layers,layers[1:])}
    cores=['a1 23 d7 68 49','a1 34 8e 96 27','12 4b d7 96 38','23 4b 79 8e 16',
           '12 34 68 79','16 27 38 49']
    def lift(code):
        W={edge[tuple(s)] for s in code.split()}
        if not W&{0,4,5,8}:W.update(route)
        for B in layers:
            U=[v for v in B if not any(e in W for e,y in inc[v])]
            if U:W.add(edge[tuple(U)])
        assert W in A
        return frozenset(W)
    P=[lift(code) for code in cores]
    assert len(P[4]^P[5])==8
    W=sumrows(P)
    assert all(x%2==0 for x in W)
    V=tuple(a//2 for a in W)
    assert parity(V)==1 and cp(V)==0
    def other(code):
        U=frozenset(route|{edge[tuple(x)] for x in code.split()})
        assert U in PM and cp(iv(U))==2*l
        return U
    N0=other('a1 b4 69 27 38 de')
    N1=other('a1 b4 23 79 68 de')
    N2=other('d7 e8 69 12 34 ab')
    assert parity(iv(N1))==1 and parity(iv(N0))==parity(iv(N2))==0
    assert lin((1,sumrows([P[0],P[3],P[4],N0])),(-1,iv(N1)))==V
    for i in range(l):
        choices=set()
        for S in P[:4]:
            e,=L[i]&S
            f,=L[i+1]&S
            a,b=E[e]
            for x,y in [E[f],E[f][::-1]]:
                Q=(S-{e,f})|{edge[a,x],edge[b,y]}
                assert Q in PM and parity(iv(Q))==0 and cp(iv(Q))==4
                assert [len(Q&D) for D in cuts]==[1+2*(j//2==i) for j in range(2*l)]
                B=lin((1,Z),(1,V),(1,iv(Q)))
                assert cp(B)==4 and parity(B)==1 and min(B)>=1
                assert all(sum(B[j] for j,y in inc[v])==r for v in vertices)
                choices.add(Q)
        assert len(choices)==8
    print(f"l={l} n={n} m={m} PM={len(PM)} A={len(A)} r={r} Q={8*l} rank(A)={m-n-l} odd={hist[l,1]}+{hist[2*l,1]}")
if __name__=='__main__':
    for l in range(3,int(sys.argv[1])+1 if len(sys.argv)>1 else 10):run(l)
