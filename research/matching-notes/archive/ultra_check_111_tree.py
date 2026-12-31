"""Independent finite checks of tree_price_test. Only stdlib and revised solve()."""
from itertools import combinations,product
from collections import Counter
from functools import lru_cache
from interval_savings import solve

totals=Counter()
def submasks(mask):
    s=mask
    while s:
        yield s
        s=(s-1)&mask

def bits(mask):
    while mask:
        v=mask&-mask
        yield v.bit_length()-1
        mask^=v

def diagrams(V):
    if not V:
        yield ()
        return
    for j in range(1,len(V)):
        for R in diagrams(V[1:j]+V[j+1:]):
            yield ((V[0],V[j]),)+R

def analyze(P):
    n=len(P)
    E=[[] for i in P]
    parts=list(range(n))
    for i,(x,y) in enumerate(P):
        for j in range(i):
            a,b=P[j]
            if (x<a<y)!=(x<b<y):
                u,v=parts[i],parts[j]
                if u==v:return
                parts=[u if t==v else t for t in parts]
                E[i].append(j)
                E[j].append(i)
    if len(set(parts))!=1:return
    totals['trees']+=1
    Y=(1<<n)-1
    N=2*n
    def vertices(A):
        return {v for i in bits(A) for v in P[i]}
    def branch(h,k):
        Q=[k]
        U={k}
        while Q:
            p=Q.pop()
            for q in E[p]:
                if q!=h and q not in U:U.add(q);Q.append(q)
        return sum(1<<u for u in U)
    H=[]
    D=[]
    shores=[]
    quad={}
    for i,(x,y) in enumerate(P):
        E[i].sort(key=lambda j:next(w for w in P[j] if x<w<y))
        B=[branch(i,k) for k in E[i]]
        first=len(D)
        prefix=0
        for a,b in zip(B,B[1:]):
            prefix|=a
            U=vertices(prefix)|{x}
            assert sum(((u+1)%N in U)!=(u in U) for u in range(N))==2
            assert sum((v in U)!=(u in U) for u,v in P)==1
            H.append(i)
            D.append(a|b)
            shores.append(U)
        for r,j in enumerate(E[i][1:-1]):
            quad[i,j]=(first+r,first+r+1)
    assert len(D)==max(0,n-2)
    four={tuple(sorted(t+quad[j,i])) for (i,j),t in quad.items() if (j,i) in quad}
    disj=[(i,j) for i,j in combinations(range(len(D)),2) if D[i]&D[j]==0]
    # Compute all feasible subsets and their unique supplementary ring matching
    # (pick one phase for the empty subset) from the original cyclic order.
    F={0:tuple((v,v+1) for v in range(0,N,2))}
    for A in range(1,Y+1):
        ends=sorted(vertices(A))
        B=[]
        for u,v in zip(ends,ends[1:]+[ends[0]+N]):
            if (v-u)%2==0:break
            B.extend((a%N,(a+1)%N) for a in range(u+1,v,2))
        else:F[A]=tuple(B)
    def S(A):
        matching=tuple(P[i] for i in bits(A))+F[A]
        out=0
        for j,U in enumerate(shores):
            count=sum((v in U)!=(u in U) for v,u in matching)
            assert count in (1,3)
            if count==3:
                assert (A>>H[j])&1
                out|=1<<j
        return out
    assert all(Y^d in F and S(Y^d)==1<<j for j,d in enumerate(D))
    assert all(Y^(D[i]|D[j]) in F for i,j in disj)
    for t in four:
        assert len(set(t))==4
        counts=[3-sum((D[j]>>v)&1 for j in t) for v in range(n)]
        assert set(counts)<={0,1}
        assert sum(v<<i for i,v in enumerate(counts)) in F
    totals['four']+=len(four)
    for A in F:
        M=S(A)
        theta=[((A>>k)&1)+sum((D[i]>>k)&1 for i in bits(M)) for k in range(n)]
        assert len(set(theta))==1 and (A in [0,Y] or M)
        if not A: continue
        for L in submasks(M):
            if len(list(bits(L)))<=theta[0]:continue
            if any((L>>i)&(L>>j)&1 for i,j in disj):continue
            assert len(list(bits(L)))==theta[0]+1
            assert any(all((L>>i)&1 for i in t) for t in four)
            totals['overfull']+=1
    totals['feasible']+=len(F)
    return Y,tuple(F),D,disj,four

def value(w,A):return sum(w[i] for i in bits(A))

@lru_cache(None)
def tagmasks(n,q):
    Y=(1<<n)-1
    tags=[t for t in product(range(q),repeat=n) if sum(t)%q]
    full=(1<<len(tags))-1
    zero=[sum(1<<j for j,t in enumerate(tags) if value(t,A)%q==0) for A in range(Y+1)]
    return full,zero

def grid(n,data,q):
    Y,F,D,disj,four=data
    full,Z=tagmasks(n,q)
    # Parallel bit positions represent distinct assignments of cyclic group labels.
    NZ=[full^Z[d] for d in D]
    eq=[Z[Y^d] for d in D]
    blocks=[]
    for i,j in disj:
        blocks.append(((i,j),(eq[i]&NZ[j])|(eq[j]&NZ[i]),0))
    for t in four:
        bad=0
        for j in t:
            b=NZ[j]
            for i in t:
                if j!=i:b &= eq[i]
            bad|=b
        blocks.append((t,bad,2))
    populations=full.bit_length()
    for w in product((-1,0,1),repeat=n):
        g=sum(w)
        if g<0:continue
        truth=full
        cost=[value(w,A) for A in F]
        for A,c in zip(F,cost):
            if c<0:truth=0;break
            if c<g:truth &= Z[A]
        ok=full
        lam=[value(w,d) for d in D]
        for i,p in enumerate(lam):
            if p>g:ok=0;break
            if p>0:ok &= eq[i]
        for t,b,target in blocks:
            if sum(lam[j] for j in t)>target*g:ok &= ~b
        assert ok==truth,(data,q,w,ok^truth)
        totals['checks'+str(q)]+=populations
        if ok and n>=3:
            assert min(c for A,c in zip(F,cost) if A not in (0,Y))==g-max(lam)
            totals['formula']+=1
            if max(lam)<0:totals['negative']+=1

def display(name,P,w,t,q):
    Y,F,D,disj,four=analyze(P)
    g=sum(w)
    tau=sum(t)%q
    print(name,"g,tau",g,tau,"positions",[(value(w,d),value(t,d)%q) for d in D],
          "disjoint",disj,"four",four,"proper",[(A,value(w,A),value(t,A)%q) for A in F if A not in (0,Y)])

def revision():
    for n,x,y,t in [(2.,0,1,1),(2,0.,1,1),(2,0,1.,1),(2,0,1,1.)]:
        try:solve(n,[(x,y,0,t,0)])
        except ValueError:continue
        raise AssertionError("float not rejected")
    assert solve(2,[(0,1,1<<20000,1,1)])[0]==1<<20000
    h=[(0,3,17,0,0)]
    leaf=[(1,5,-1,1,1),(1,5,1,1,1),(2,4,0,0,0)]
    assert solve(6,h,leaf)[0]==18 and solve(6,h,leaf[::2]) is None
    assert solve(6,h+[(1,5,-1,1,0),(2,4,0,0,0)])[0]==16
    print("revised solve ok")

if __name__=="__main__":
    revision()
    for n in range(1,8):
        totals.clear()
        for P in diagrams(tuple(range(2*n))):
            data=analyze(P)
            if data is not None and n<=6:
                for q in (2,3):grid(n,data,q)
        print(n,dict(totals),flush=True)
    double=((0,6),(3,9),(1,11),(5,7),(2,4),(8,10))
    star=((0,5),(1,9),(2,8),(3,7),(4,6))
    tri=((0,3),(1,5),(2,4))
    display("four-binary",double,[0,0,1,1,1,1],[0,1,0,0,1,1],2)
    display("four-group",double,[0,0,0,0,0,1],[0,1,0,0,2,1],3)
    display("four-tight",double,[1,1,0,0,0,0],[0,1,0,0,1,1],2)
    display("two",star,[0,1,0,0,0],[1,1,0,0,2],3)
    display("negative",tri,[2,-1,0],[1,0,0],2)
    display("zero-label-negative",tri,[-1,1,1],[0,1,0],3)
    display("target-only",tri,[0,1,0],[2,2,0],3)


def chain_example(s):
    # Vertex indices h,k,a,b,c and the branch r_0,...,r_(2s).
    h,k,a,b,c=range(5)
    C=[h,a,b,k,b,5,h,5,c,k,c,a]
    for j in range(1,2*s+1):
        i=C.index(5+j-1)
        C[i:i+1]=[5+j,5+j-1,5+j]
    n=6+2*s
    P=tuple(tuple(i for i,x in enumerate(C) if x==v) for v in range(n))
    Y,F,D,disj,four=analyze(P)
    w=[0,2,1,-1,-1]+[2,0]*s+[1-2*s]
    t=[0,1,0,1,1]+[0]*(2*s+1)
    lam=[value(w,d) for d in D]
    assert not disj and len(four)==1
    assert lam==[1]*4+[0,2]*s and all(value(t,d)%2 for d in D)
    A=3+sum(1<<(5+j) for j in range(1,2*s,2))
    S=[i for i,M in enumerate(lam) if M>0]
    assert A in F and value(w,A)==2 and value(t,A)%2
    assert all(((A>>v)&1)+sum((D[i]>>v)&1 for i in S)==s+3 for v in range(n))
    assert all(value(w,R)>=2*(value(t,R)%2) for R in F)
    assert min(value(w,R) for R in F if R not in [0,Y])==2-max(lam)
    print("chain",s,"feasible",len(F),"theta",s+3,"u",len(S))
if __name__=="__main__":
    for s in range(5):chain_example(s)
