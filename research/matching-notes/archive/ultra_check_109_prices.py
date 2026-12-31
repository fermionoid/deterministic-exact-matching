"""Round 109. Integer witnesses and a signed grid. Standard Python 3 only."""
from itertools import product, combinations
from math import inf
from collections import Counter

def edge(i,j):
    return tuple(sorted((i,j)))

def pm(V,edges):
    if not V:
        yield frozenset()
        return
    i=min(V)
    for e in edges:
        if i in e and V.issuperset(e):
            for m in pm(V.difference(e),edges):
                yield m|{e}

def plus(*routes):
    return frozenset().union(*routes)

class Test:
    def __init__(self,n,k,W):
        self.n=n
        self.C={edge(i,(i+1)%n) for i in range(n)}
        self.F={edge(n+2*i,n+2*i+1) for i in range(k)}
        self.out=plus(*self.F)
        self.V=set(range(n))|self.out
        self.W=tuple(W)
        self.E=set(W)|self.F|self.C
        assert self.C.isdisjoint(W) and self.F.isdisjoint(W)
        self.pm=list(pm(self.V,self.E))
        self.query={}
        for size in range(k+1):
            for F0 in combinations(sorted(self.F),size):
                for x in combinations(range(n),2):
                    vertices=(self.out-plus(*F0))|set(x)
                    self.query[x, frozenset(F0)]=list(pm(vertices,self.E-self.C))
    def val(self,m):
        return sum(self.w.get(e,0) for e in m)
    def tag(self,m):
        return len(set(m)&self.lab)%2
    def setval(self,w,lab):
        self.w=dict(zip(self.W,w))
        self.lab=set(lab)
        assert self.lab<=set(self.W) and len(self.w)==len(w)==len(self.W)
        rows=[(self.val(m),self.tag(m)) for m in self.pm]
        assert min(c for c,p in rows)==0
        self.g=min((c for c,p in rows if p),default=inf)
        return sorted(rows)
    def minimum(self,chord,F0=(),parity=None):
        return min((self.val(m) for m in self.query[edge(*chord),frozenset(F0)]
                    if parity is None or self.tag(m)==parity),default=inf)

# Each route is specified by its non-F edges.
a,b,c,d,h,t,x=(0,8),(2,9),(4,8),(6,9),(1,5),(3,7),(0,2)
F=(8,9)
W=(a,b,c,d,h,t,x)
L=(c,d,t)

def witnesses():
    G=Test(8,1,W)
    Y=plus((x,h,t,c,d))
    for name,w in [('filtered',(0,0,0,0,0,0,1)),('negative-mu',(0,1,-1,0,1,0,2)),
                   ('must-delete',(0,0,2,0,0,0,1))]:
        rows=G.setval(w,L)
        assert Y in G.pm and G.tag(Y)==1 and G.val(Y)==G.g
        e0,e1,f=G.val([x]),G.val([a,b]),G.val([c,d])
        assert G.minimum(x,(),0)==e1<e0==G.minimum(x,[F])
        A=e0+G.val([t])
        A1=e1+G.val([t])
        B=f+G.val([t])
        assert G.tag([a,b])==G.tag([x]) and G.tag([t])!=G.tag([c,d])
        assert A1+B>=0 and G.g-e0+e1+min(A1,B)>=0
        print(name,rows,"a,b -> a',b'",(A,B),(A1,B),"price",G.g,"->",G.g-e0+e1)
    P=Test(8,1,W[:-1])
    assert P.setval((0,)*6,L)==[(0,0)]*6
    assert P.g==inf and P.tag([a,b,c,d,h,t])==1
    assert all(P.minimum(pair)==0 for pair in [x,h,t,(4,6)])
    print("zero-Lambda without protection",P.g,0)
    # h=03, e=15, f=24. Alternative path from e through F=67 flips the label.
    H=Test(6,1,[(0,3),(1,5),(2,4),(1,6),(5,7)])
    for w,lam in [((2,1,-2,0,0),-1),((1,1,-1,0,0),0)]:
        rows=H.setval(w,[(1,5)])
        assert H.g==1 and w[1]+w[2]==lam
        assert H.minimum((1,5))==0 and H.minimum((1,5),(),1)==1
        print("single exception",lam,rows)

def mask(R):
    return sum(1<<i for i,e in enumerate(W) if e in R)

def grid():
    G=Test(8,1,W)
    true=[mask(m) for m in G.pm]
    # For each incidence vector recover its weight and parity. Two possible
    # compressions of four spokes, ordered (left, middle, right, center).
    trees=[((a,b),(t,),(c,d),(h,)),((a,d),(h,),(c,b),(t,))]
    tags=[[bin(i&j).count("1")%2 for i in range(128)] for j in range(128)]
    counts=Counter()
    # The simple actual tree Y uses direct x, center h, and t and the 46 path.
    Y=mask([x,h,t,c,d])
    triples=[tuple(mask(u) for u in T) for T in trees]
    targets=[(x,(x,)),(h,(h,)),(t,(t,)),((4,6),(c,d))]
    queries=[(mask(r),[mask(m) for m in G.query[u,frozenset()]]) for u,r in targets]
    for prices in product((-1,0,1),repeat=7):
        ws=[0]
        for p in prices:ws += [v+p for v in ws]
        if min(ws[i] for i in true)<0:continue
        counts['ordinary']+=1
        for lab in tags:
            g=min((ws[i] for i in true if lab[i]),default=inf)
            counts['inputs']+=1
            for l,m,r,z in triples:
                C=ws[l]+ws[m]+ws[r]+ws[z]
                if (lab[l]^lab[m]^lab[r]^lab[z])==0 or C>=g:continue
                A=ws[l]+ws[m]
                B=ws[m]+ws[r]
                assert lab[l]!=lab[m]!=lab[r] and A+B>=0 and C+min(A,B)>=0
                counts['low']+=1
                if g!=inf:counts['finite_low']+=1
            if not lab[Y] or ws[Y]!=g:continue
            D=[(mask([x,t]),{0,2},frozenset()),(mask([c,d,t]),{2,3},frozenset([F]))]
            lam=max((ws[i] for i,_,_ in D if lab[i]),default=-inf)
            if lam<=0:
                cheaper=0
                for r,ms in queries:
                    assert min(ws[i] for i in ms if lab[i]==lab[r])==ws[r]
                    cheaper+=int(min(ws[i] for i in ms)<ws[r])
                assert cheaper<=1
                counts['nonpositive']+=1
            if lam>=0:
                for i,inside,blocked in D:
                    if not lab[i] or ws[i]!=lam:continue
                    for j,(u,r) in enumerate(targets):
                        if j in inside:continue
                        assert ws[mask(r)]==min(ws[mask(q)] for q in G.query[u,blocked])
                    counts['protected']+=1
                    if ws[mask([a,b])]<ws[mask([x])] and 0 not in inside:
                        counts['needed_delete']+=1
    print("grid",dict(counts))


def asymmetric():
    # Insert a five-vertex interval in place of vertex 1 of the eight-cycle.
    R=[0,11,12,13,14,15,2,3,4,5,6,7]
    C={edge(i,j) for i,j in zip(R,R[1:]+R[:1])}
    H=edge(13,5)
    l,m=(11,15),(12,14)
    weights={a:0,b:1,c:-1,d:0,H:6,t:0,l:-5,m:0}
    S={11,12,13,14,15}
    pot={v:(1 if v%2 else -1) for v in S}
    for u,v in weights:
        weights[u,v]+=100*(int((u in S)!=(v in S))-pot.get(u,0)-pot.get(v,0))
    labels={c,d,H,t,l}
    val=lambda M:sum(weights.get(q,0) for q in M)
    tag=lambda M:len(set(M)&labels)%2
    actual=list(pm(set(R)|{8,9},C|{F}|set(weights)))
    assert min(map(val,actual))==0
    g=min(val(M) for M in actual if tag(M))
    C0,A,B,s=val(weights),val([a,b,t]),val([c,d,t]),val([l,m])
    assert tag(weights)==tag([a,b,t])==tag([c,d,t])==tag([l,m])==1
    assert (C0,g,A,B,s)==(1,5,1,-1,-5) and g+s==C0+min(A,B)
    print("asymmetric",len(actual),sorted((val(M),tag(M)) for M in actual),C0,g,A,B,s)

def face_support():
    W0=[(0,3),(6,8),(7,9),(0,6),(0,7),(3,8),(3,9)]
    G=Test(6,2,W0)
    G.setval([1,1,1,0,0,0,0],[(6,8),(0,7)])
    sub=G.query[(0,3),frozenset()]
    rows=sorted((G.val(M),G.tag(M)) for M in sub)
    assert rows==[(1,0)]*3+[(3,1)]
    assert set().union(*(M for M in sub if G.val(M)==1))==set(W0)|G.F
    print("support",rows)

if __name__=="__main__":
    witnesses()
    grid()
    asymmetric()
    face_support()
