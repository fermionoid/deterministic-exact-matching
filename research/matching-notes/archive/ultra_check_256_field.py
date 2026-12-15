"""Additional check for sections 5 and 6. Exhaust all star settings of small examples."""
from collections import Counter
from itertools import combinations

def field(L):
    l=1
    while (1<<l)-1<=L:l+=1
    q=1<<l
    if l==1:return [1],[None,0]
    # Search defining polynomials and test theta = X, exponents from 1.
    for poly in range(q+1,2*q,2):
        a=1; seq=[]
        for j in range(q-1):
            a<<=1
            if a>=q:a^=poly
            seq.append(a)
        if len(set(seq))==q-1 and seq[-1]==1 and 0 not in seq:
            E=[1]+seq[:-1]; log=[None]*q
            for j,x in enumerate(E):log[x]=j
            return E,log
    raise AssertionError()

def audit(n,edges,r,bip):
    m=len(edges);a=m+1;T=(n-1)*a+r;b=(n+1)*a
    pm={sel for sel in combinations(range(m),n)
        if len({v for i in sel for v in edges[i][:2]})==2*n and sum(edges[i][2] for i in sel)==r}
    V=[v for u in edges for v in u[:2]]
    by=[[i for i,v in enumerate(V) if v==j] for j in range(2*n)]
    pos={g[0] for g in by}
    sw=[]
    def star(g):
        for v in g[1:]:sw.append((g[0],v))
    for g in by:star(g)
    Q=[]
    for plus in (True,False):
        channels=[i for i in range(2*m) if (i in pos)==plus]
        if bip:
            left=[i for i in channels if V[i]<n]
            right=[i for i in channels if V[i]>=n]
            Q+=list(zip(left,right))
            star(left)
        else:
            star(channels)
            Q+=list(zip(channels[::2],channels[1::2]))
    s=len(sw)
    W=[]
    wire=[[] for _ in V]
    for j,(u,v) in enumerate(sw):
        wire[u].append((4*j,4*j+2))
        wire[v].append((4*j+1,4*j+3))
    N=4*s
    fallback=[]
    for J in wire:
        if not J:
            J.append((N,N+1))
            fallback.append((N,N+1,0))
            N+=2
        W.extend((x[1],y[0],0) for x,y in zip(J,J[1:]))
    assert N<=20*m
    P=[(wire[2*i][0][0],wire[2*i+1][0][0],e[2]) for i,e in enumerate(edges)]
    R=[(wire[i][-1][1],wire[j][-1][1],-T if h==0 else a if h<n else b) for h,(i,j) in enumerate(Q)]
    W+=P+R
    assert sorted(i for e in W for i in e[:2])==list(range(N))
    L=sum(abs(e[-1]) for e in W)
    E,lg=field(L)
    mod=len(E)
    def gauss(A,d):
        top=0
        for j in range(d):
            p=next((i for i in range(top,d) if A[i][j]),None)
            if p is None:continue
            A[p],A[top]=A[top],A[p]
            h=lg[A[top][j]]
            A[top]=[E[(lg[x]-h)%mod] if x else 0 for x in A[top]]
            for i in range(d):
                if i==top or not A[i][j]:continue
                h=lg[A[i][j]]
                for t,v in enumerate(A[top]):
                    if v:A[i][t]^=E[(h+lg[v])%mod]
            top+=1
        return d-top
    D=[(4*j+c,4*j+c+1) for j in range(s) for c in (0,2)]
    H=None;passed=set();two=set();tot=sing=0
    for bits in range(1<<s):
        Z=fallback[:]
        for j in range(s):
            t=bits>>j&1
            Z.extend(((4*j,4*j+2+t,0),(4*j+1,4*j+3-t,0)))
        A=[[0]*(N+(2*s if bits==0 else 0)) for _ in range(N)]
        adj=[[] for _ in range(N)]
        for i,j,w in W+Z:
            assert not A[i][j]
            A[i][j]=A[j][i]=E[w%mod]
            adj[i].append(j);adj[j].append(i)
        assert all(len(z)==2 for z in adj)
        if bits==0:
            for j,(x,y) in enumerate(D):A[x][N+j]=A[y][N+j]=1
        null=gauss(A,N)
        assert null in (0,2)
        if bits==0 and not null:
            H=[[int((i^1)==j)^A[x][N+j]^A[y][N+j] for j in range(2*s)] for i,(x,y) in enumerate(D)]
            assert all(not H[i][i] for i in range(2*s))
        if H is not None:
            I=[i for i in range(2*s) if bits>>(i//2)&1]
            assert gauss([[H[i][j] for j in I] for i in I],len(I))==null
        seen=set();count=0
        for x in range(N):
            if x in seen:continue
            count+=1
            z=x;u=-1;C=set()
            while z not in C:
                C.add(z);seen.add(z)
                u,z=z,next(t for t in adj[z] if t!=u)
            if R[0][0] in C:
                choice=tuple(i for i,e in enumerate(P) if e[0] in C)
                zero=sum(w for t,v,w in W if t in C)==0
        assert bool(null)==zero
        tot+=1
        if null:
            sing+=1
            passed.add(choice)
            if count==1+int(m>n):two.add(choice)
    assert passed==two==pm
    return tot,sing,H is not None

if __name__=='__main__':
    tests=[
        (1,[(0,1,0)],True),
        (1,[(0,1,1),(0,1,0)],True),
        (2,[(0,2,0),(0,3,1),(1,2,1),(1,3,0)],True),
        (2,[(0,1,1),(1,2,0),(0,2,1),(2,3,0)],False),
        (2,[(0,1,1),(2,3,0),(2,3,0)],False)]
    agg=Counter()
    for n,edges,bip in tests:
        for r in range(n+1):
            total,positive,regular=audit(n,edges,r,bip)
            agg['states']+=total;agg['singular']+=positive
            agg['regular base cases']+=regular
            agg['states with H']+=total*regular
            print(n,len(edges),r,bip,total,positive,regular)
    print(agg)

