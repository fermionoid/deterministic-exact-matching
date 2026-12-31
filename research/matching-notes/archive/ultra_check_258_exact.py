"""Finite Q[i] checks on independently constructed compressed circuits.
Use only Python standard library. Matrices are sparse row dictionaries.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from random import Random

class Q:
    __slots__=('a','b')
    def __init__(self,a=0,b=0):
        self.a=F(a);self.b=F(b)
    def __bool__(self):return bool(self.a or self.b)
    def __eq__(self,v):
        if type(v)!=Q:v=Q(v)
        return self.a==v.a and self.b==v.b
    def __add__(self,v):
        if type(v)!=Q:v=Q(v)
        return Q(self.a+v.a,self.b+v.b)
    __radd__=__add__
    def __neg__(self):return Q(-self.a,-self.b)
    def __sub__(self,v):return self+(-v)
    def __rsub__(self,v):return (-self)+v
    def __mul__(self,v):
        if type(v)!=Q:return Q(self.a*v,self.b*v)
        return Q(self.a*v.a-self.b*v.b,self.a*v.b+self.b*v.a)
    __rmul__=__mul__
    def bar(self):return Q(self.a,-self.b)
    def inv(self):
        t=self.a**2+self.b**2
        return Q(self.a/t,-self.b/t)
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        if n==0:return Q(1)
        u=self**(n//2)
        return u*u*self if n%2 else u*u
    def __repr__(self):return f'({self.a},{self.b})'

def phase(m):return Q(m,1)*Q(m,-1).inv()

def eye(n):return [{j:Q(1)} for j in range(n)]
def add(A,B,c=1):
    ans=[]
    for x,y in zip(A,B):
        z=x.copy()
        for j,v in y.items():
            w=z.get(j,0)+v*c
            if w:z[j]=w
            else:z.pop(j,None)
        ans.append(z)
    return ans
def scale(A,v):return [{j:z*v for j,z in row.items()} for row in A]
def star(A):
    R=[{} for _ in A]
    for i,row in enumerate(A):
        for j,z in row.items():R[j][i]=z.bar()
    return R
def mul(A,B):
    C=[]
    for row in A:
        r={}
        for k,v in row.items():
            for j,w in B[k].items():r[j]=r.get(j,0)+v*w
        C.append({j:v for j,v in r.items() if v})
    return C
def principal(A,S):
    ind={x:i for i,x in enumerate(S)}
    return [{ind[j]:z for j,z in A[u].items() if j in ind} for u in S]
def eliminate(A,invert=False,psd=False):
    n=len(A);a=[r.copy() for r in A]
    if psd:assert a==star(a)
    if invert:
        for j,row in enumerate(a):row[n+j]=Q(1)
    rank=0
    for j in range(n):
        if psd:
            entry=a[j].get(j,Q())
            assert entry.b==0 and entry.a>=0
            if not entry:
                assert not a[j]
                continue
            pv=j
        else:
            pv=next((s for s in range(rank,n) if j in a[s]),None)
            if pv is None:continue
            a[rank],a[pv]=a[pv],a[rank]
            pv=rank
        row=a[pv]
        iv=row[j].inv()
        if invert:a[pv]=row={h:v*iv for h,v in row.items()}
        for k in range(0 if invert else pv+1,n):
            if k==pv or j not in a[k]:continue
            f=a[k][j] if invert else a[k][j]*iv
            for h,v in row.items():
                w=a[k].get(h,0)-v*f
                if w:a[k][h]=w
                else:a[k].pop(h,None)
        rank+=1
    if not invert:return n-rank
    assert n==rank
    return [{j-n:v for j,v in row.items() if j>=n} for row in a]

def make(n,edges,r,bip,rho=False,flip=False):
    # Bipartition is vertices 0..n-1 against n..2n-1. Edges are ordered L to R.
    m=len(edges)
    V=[v for e in edges for v in e[:2]]
    lists=[[j for j,x in enumerate(V) if x==u] for u in range(2*n)]
    pos={g[0] for g in lists}
    switches=[]
    def arrange(g):
        for j in g[1:]:switches.append((g[0],j))
    for g in lists:arrange(g)
    out=[]
    for hot in (True,False):
        g=[j for j in range(2*m) if (j in pos)==hot]
        if bip:
            l=[i for i in g if V[i]<n]
            rr=[i for i in g if V[i]>=n]
            assert len(l)==len(rr)
            out.extend(zip(l,rr));arrange(l)
        else:
            out.extend(zip(g[::2],g[1::2]));arrange(g)
    a=m+1
    ws=[e[2] for e in edges]+[-((n-1)*a+r)]+[a]*(n-1)+[(n+1)*a]*(m-n)
    M=16*(1+sum(map(abs,ws)))
    zeta=phase(M)
    wire=[[] for _ in V]
    change=[]
    for j,(u,v) in enumerate(switches):
        wire[u].append((4*j,4*j+2));wire[v].append((4*j+1,4*j+3))
        change.append((4*j,4*j+1,4*j+2,4*j+3))
    N=4*len(switches);dummy=[]
    for g in wire:
        if not g:g.append((N,N+1));dummy.append((N,N+1));N+=2
    left=[];right=[]
    for i,g in enumerate(wire):
        for l,h in g:
            if V[i]<n:left.append(l);right.append(h)
            else:left.append(h);right.append(l)
    L={u:i for i,u in enumerate(sorted(left))}
    R={v:i for i,v in enumerate(sorted(right))}
    size=N//2 if bip else N
    W=[{} for _ in range(size)]
    def ins(A,u,v,b):
        if bip:
            if u not in L:u,v=v,u
            A[L[u]][R[v]]=b
        else:
            A[u][v]=b;A[v][u]=-b
    for g in wire:
        for e,f in zip(g,g[1:]):ins(W,e[1],f[0],Q(1))
    for j,(u,v,c) in enumerate(edges):
        z=zeta**c
        if rho:z=z*phase(16**(j//2+1)*M)**(1-2*(j%2))
        ins(W,wire[2*j][0][0],wire[2*j+1][0][0],z)
    for j,(i,h) in enumerate(out):
        z=zeta**ws[m+j]
        ins(W,wire[i][-1][1],wire[h][-1][1],-z if flip and not j else z)
    I=eye(size)
    assert mul(star(W),W)==I
    def U(bits):
        Z=[{} for _ in range(size)]
        for u,v in dummy:ins(Z,u,v,Q(1))
        for j,(u,v,h,k) in enumerate(change):
            if bits>>j&1:k,h=h,k
            ins(Z,u,h,Q(1));ins(Z,v,k,Q(1))
        assert mul(star(Z),Z)==I
        return scale(mul(star(Z),W),1 if bip else -1)
    cols=[tuple(R[v] for v in t if v in R) for t in change] if bip else []
    return U,I,cols,M,N,len(change)

def truth(n,edges,r):
    return any(sum(edges[i][2] for i in J)==r and len({x for i in J for x in edges[i][:2]})==2*n
               for J in combinations(range(len(edges)),n))

def paired(n,edges,r,lab=True,witness=None):
    dble=[(a,b+2*n,c) for u,v,c in edges for a,b in ((u,v),(v,u))]
    U,I,cols,M,N,k=make(2*n,dble,2*r,True,rho=lab)
    u=U(0)
    if eliminate(add(I,u,-1)):
        if lab: assert truth(n,edges,r)
        return 'base',k,1,1
    K=mul(add(I,u),eliminate(add(I,u,-1),invert=True))
    H=[{} for _ in range(k)]
    for i,(a,b) in enumerate(cols):
        for j,(c,d) in enumerate(cols):
            z=(K[a].get(c,0)-K[b].get(c,0)-K[a].get(d,0)+K[b].get(d,0))*Q(0,F(1,2))
            if z:H[i][j]=z
    assert H==star(H)
    rng=Random(258)
    full=k<=8
    masks=range(1<<k) if full else [0,(1<<k)-1]+[rng.randrange(1<<k) for _ in range(12)]
    if witness is not None:
        masks=[witness]
        full=False
    zeros=0
    for x in masks:
        S=[j for j in range(k) if x>>j&1]
        u1=U(x)
        copy=u[:]
        for j in S:
            a,b=cols[j]
            copy[a],copy[b]=copy[b],copy[a]
        assert copy==u1
        null=eliminate(add(I,u1,-1))
        assert null==eliminate(principal(H,S)) and null<=1
        zeros+=null
    if lab and (full or zeros):assert bool(zeros)==truth(n,edges,r)
    return 'all' if full else 'sample',k,len(masks),zeros


def continuous(n,edges,r,bip):
    stats=Counter()
    for rev in ([False] if bip else [False,True]):
        U,I,cols,M,N,k=make(n,edges,r,bip,flip=rev)
        def C(u):
            return scale(add(scale(I,2),add(u,star(u)),-1),F(1,4))
        base=C(U(0));step=[]
        for i in range(k):
            step.append(add(C(U(1<<i)),base,-1))
            rank=len(I)-eliminate(step[-1])
            assert rank<=(2 if bip else 4)
        gap=F(1,16*M*M*N*N)
        rng=Random(4)
        full=k<=5
        masks=range(1<<k) if full else [0,(1<<k)-1]+[rng.randrange(1<<k) for _ in range(8)]
        for x in masks:
            u=U(x)
            c=C(u)
            c1=base
            for i in range(k):
                if x>>i&1:c1=add(c1,step[i])
            assert c==c1
            f=add(I,u,-1)
            assert c==scale(mul(star(f),f),F(1,4))
            null=eliminate(c,psd=True)
            assert null==eliminate(f) and null in (0,1 if bip else 2)
            eliminate(add(I,c,-1),psd=True)
            if not null:assert eliminate(add(c,I,-gap),psd=True)==0
            stats['corners']+=1
            stats['singular']+=bool(null)
        for j in range(min(k,4)):
            # Interior of a one-dimensional face.
            c=add(base,scale(step[j],F(1,3)))
            ker=eliminate(c,psd=True)
            eliminate(add(I,c,-1),psd=True)
            if ker:assert eliminate(base) and eliminate(C(U(1<<j)))
            if not truth(n,edges,r):assert eliminate(add(c,I,-gap),psd=True)==0
            avg=scale(add(scale(U(0),2),U(1<<j)),F(1,3))
            f=add(I,avg,-1)
            assert c==C(avg) and c!=scale(mul(star(f),f),F(1,4))
            stats['interior']+=1
    if full or stats['singular']:assert bool(stats['singular'])==truth(n,edges,r)
    return stats

if __name__=='__main__':
    cases=[
        (1,[(0,1,0)],0),
        (1,[(0,1,0)],1),
        (1,[(0,1,0),(0,1,1)],1),
        (2,[(0,2,0),(1,3,1)],0),
        (2,[(0,2,0),(1,3,1)],1),
        (2,[(0,2,0),(0,3,1),(1,2,1)],1),
        (2,[(0,2,1),(1,2,0),(0,3,0),(1,3,1)],1),
        (2,[(0,1,0),(1,2,0),(2,0,0),(2,3,1)],1),
    ]
    for n,e,r in cases:
        print('cover',n,len(e),r,truth(n,e,r),paired(n,e,r),flush=True)
    for n,e,r in cases:
        for bip in ([True,False] if all(i<n<=j for i,j,c in e) else [False]):
            print('cube',n,len(e),r,bip,continuous(n,e,r,bip),flush=True)

    for lab in (False,True):
        n,e,r=cases[6]
        z=paired(n,e,r,lab,406)
        print('square mask 406, phases',lab,z)
        assert z[-1]==int(not lab)
    n,e,r=cases[7]
    z=paired(n,e,r,True,904)
    print('triangle-tail mask 904',z)
    assert z[-1]==1
