"""Exact multivariate Cramer numerators for cyclic q and G, h=2.
Use base-16 exponent digits, no field evaluation, no external packages.
"""
from itertools import combinations,permutations,product
from collections import Counter
one={0:1}
zero={}
def plus(*items):
    y=Counter()
    for item in items:y.update(item)
    return {k:x for k,x in y.items() if x}
def scale(x,c):return {a:b*c for a,b in x.items()} if c else {}
def times(*items):
    out=one
    for item in items:
        y=Counter()
        for a,b in out.items():
            for u,v in item.items():
                assert all((a//16**j)%16+(u//16**j)%16<16 for j in range(NE))
                y[a+u]+=b*v
        out={k:x for k,x in y.items() if x}
    return out
def deriv(x,j):
    s=16**j
    return {a-s:b*(a//s%16) for a,b in x.items() if a//s%16}
def det(M):
    return plus(*(scale(times(*(M[i][j] for i,j in enumerate(perm))),
                        (-1)**sum(a>b for a,b in combinations(perm,2)))
                  for perm in permutations(range(len(M)))))
def minor(M,i,j):
    return [row[:j]+row[j+1:] for k,row in enumerate(M) if i!=k]
def tensor(p,q):
    return [scale(v,u) for u in p for v in q]
def Cvalue(C,p,q):
    return plus(*(times(y,w) for y,w in zip(C,tensor(p,q))))

def verify(n,roots,arcs,example=False):
    global NE
    NE=len(arcs)
    A=[[one if v==w else zero for w in range(n)] for v in range(n)]
    H=[[zero,zero] for _ in range(n)]
    for j,(u,v) in enumerate(arcs):
        X={16**j:1}
        if v<n:A[u][v]=plus(A[u][v],scale(X,-1))
        else:
            for i,c in enumerate(roots[v-n]):
                H[u][i]=plus(H[u][i],scale(X,c))
    denom=det(A)
    assert denom[0]==1
    G=[[scale(det(minor(A,w,v)),(-1)**(w+v)) for w in range(n)] for v in range(n)]
    q=[[plus(*(times(G[v][u],H[u][i]) for u in range(n))) for i in (0,1)]
       for v in range(n)]+[[scale(denom,c) for c in root] for root in roots]
    for a,(v,w) in enumerate(arcs):
        for u,i in product(range(n),range(2)):
            assert plus(times(deriv(q[u][i],a),denom),
                        scale(times(q[u][i],deriv(denom,a)),-1))==times(G[u][v],q[w][i])
    V=list(range(len(q)))
    def paths(v,gone):
        if v>=n:
            yield gone|{v},v
        else:
            for s,t in arcs:
                if s==v and t not in gone|{v}:yield from paths(t,gone|{v})
    routes={v:list(paths(v,set())) for v in V}
    def disjoint(i,j):
        return any(U.isdisjoint(W) and roots[s-n][0]*roots[t-n][1]!=
                   roots[s-n][1]*roots[t-n][0]
                   for U,s in routes[i] for W,t in routes[j])
    indep=set()
    for v in V:
        assert any(q[v])==any(any(roots[i-n]) for _,i in routes[v])
    for i,j in combinations(V,2):
        val=bool(det([q[i],q[j]]))
        assert val==disjoint(i,j)
        if val:indep.add((i,j))
    print("vertices, arcs, derivative entries, independent pairs",
          len(V),len(arcs),2*n*len(arcs),len(indep))
    if example:
        # 3-cycle with an independent exit to each of three fixed root lines.
        # Set C by cofactor interpolation from three diagonal tensors.
        p=[(1,0),(0,1),(1,1)]
        diagonal=[tensor(p[i],q[i]) for i in range(3)]
        C=[scale(det([r[:j]+r[j+1:] for r in diagonal]),(-1)**j) for j in range(4)]
        assert any(C)
        states=[{i for i in range(3) if Cvalue(C,p[i],col)} for col in q]
        assert all(states[i]==set(range(3))-{i} for i in range(3))
        # Derivative on the C side. C*Q=0 on the diagonal, Q=denom*q.
        for j in range(3):
            v,w=arcs[j]
            for i in range(3):
                b=Cvalue(C,p[i],q[w])
                dc=Cvalue([deriv(c,j) for c in C],p[i],q[i])
                assert not plus(times(b,G[i][v]),times(dc,denom))
        print("nonzero sets in cycle",states[:3],"on roots",states[3:])

if __name__=="__main__":
    verify(3,[(1,0),(0,1),(1,1)],[(0,1),(1,2),(2,0),(0,3),(1,4),(2,5)],True)
    verify(3,[(1,0),(0,0),(2,0),(0,1)],[(0,1),(1,0),(1,2),(2,2),
        (0,1),(1,3),(1,5),(2,4),(2,6)])
    verify(4,[(1,2),(3,6),(1,-2)],[(0,1),(1,2),(2,3),(3,0),(2,0),
        (1,4),(0,5),(2,6)])

