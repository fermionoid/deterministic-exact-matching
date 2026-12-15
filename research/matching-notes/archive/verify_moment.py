"""Signed square and exact PSD checks for root edge moment matrices."""
from pathlib import Path

def extra_linear(m,r,name):
    """Verify an additive array. We never need to count the genuine matchings."""
    from functools import lru_cache
    from itertools import combinations
    E=[(i,m+(i+d)%m,int(d in (1,r))) for i in range(m) for d in (0,2,1,r)]
    V=set(range(2*m))
    adj=[[] for v in V]
    for i,j,c in E:
        adj[i].append((j,c))
        adj[j].append((i,c))
    D=None
    data={}
    for line in Path(__file__).with_name(name).read_text().splitlines():
        a,*f=line.split()
        if a=='scale':
            assert D is None
            D=int(f[0])
            continue
        k=tuple(map(int,a.split(','))) if a!='-' else ()
        t,q=map(int,f)
        assert t not in data.setdefault(k,{}) and q>0
        data[k][t]=q
    assert D>0
    def canon(U):
        if not U:return ()
        L=[i for i in U if i<m]
        R=[i-m for i in U if i>=m]
        return min(tuple(sorted((x-a)%m for x in A)+sorted(m+(x-a)%m for x in B))
                   for A,B in ((L,R),([-i for i in R],[-i for i in L])) for a in A)

    def optimize(U,flip):
        # Maintain a minimum-cost injection for each left prefix by a
        # minimum-cost augmenting path (distances by repeated relaxation).
        R=set(range(m,2*m))-U
        mate={}
        pathcost={}
        for root in sorted(set(range(m))-U):
            d={root:0}
            pred={}
            for sweep in range(2*m):
                change=False
                for i in [root,*mate.values()]:
                    if i not in d:continue
                    for j,w in adj[i]:
                        if j not in R or mate.get(j)==i:continue
                        z=d[i]+(w^flip)
                        if z<d.get(j,10*m):
                            d[j]=z
                            pred[j]=i
                            change=True
                for j,i in mate.items():
                    if j in d and d[j]-pathcost[j]<d.get(i,10*m):
                        d[i]=d[j]-pathcost[j]
                        pred[i]=j
                        change=True
                if not change:break
            else:raise ArithmeticError('negative circuit')
            j=min((d[j],j) for j in R-set(mate) if j in d)[1]
            while True:
                i=pred[j]
                mate[j]=i
                pathcost[j]=d[j]-d[i]
                if i==root:break
                j=pred[i]
        assert set(mate)==R and set(mate.values())==set(range(m))-U
        assert all((j,pathcost[j]^flip) in adj[i] for j,i in mate.items())
        return sum(x^flip for x in pathcost.values())

    seen=set()
    @lru_cache(None)
    def read(k):
        L=[0]*(m+1)
        if k in data:
            seen.add(k)
            U=set(k)
            a,b=optimize(U,0),optimize(U,1)
            # For every matching of the residual graph, cost and the sum
            # of remaining vertex indices agree modulo two.
            for t,q in data[k].items():
                assert a<t<b and (sum(V-U)-t)%2==1
                assert q<D*len(E)**(m-len(U)//2)
                L[t]=q
        return tuple(L)
    Z={}
    for s in range(3):
        for X in combinations(range(m),s):
            for Y in combinations(range(m,2*m),s):
                U=frozenset(X+Y)
                Z[U]=read(canon(U))
    assert seen==set(data)
    checked=0
    for U,z in Z.items():
        if len(U)>2:continue
        red=[0]*(m+1)
        for i in V-U:
            L=[0]*(m+1)
            for j,c in adj[i]:
                if j not in U:
                    B=Z[U|{i,j}]
                    assert not B[-1]
                    for t,q in enumerate(B[:-1]):
                        L[t+c]+=q
                        if i<j and c:red[t+1]+=q
            assert tuple(L)==z
            checked+=m+1
        assert red==[v*t for t,v in enumerate(z)]
        checked+=m+1
    assert Z[frozenset()][9]==10*D
    print(name,len(Z),'balanced sets',checked,'equations',len(data),'orbits',
          sum(map(len,data.values())),'entries',flush=True)

def psd(H):
    # Symmetric fraction-free elimination on the shrinking principal block.
    assert all(x==H[j][i] for i,row in enumerate(H) for j,x in enumerate(row))
    old=1
    rank=0
    while H:
        a=H[0][0]
        if a<0:raise ValueError(("negative diagonal",a,rank))
        if a==0:
            if any(H[0]):raise ValueError(("nonzero off zero diagonal",rank))
            H=[row[1:] for row in H[1:]]
            continue
        rank+=1
        row=H[0][1:]
        out=[]
        for i,R in enumerate(H[1:]):
            v=[]
            for j,c in enumerate(R[1:]):
                q,r=divmod(a*c-row[i]*row[j],old)
                assert not r
                v.append(q)
            out.append(v)
        H=out
        old=a
    return rank


def verify(m,r,name,square=None,extra=False):
    # The extra table is supported on the wrong parity. Its moments add
    # to the (automatically PSD) true moments at every level.
    from functools import lru_cache
    from verify_hole_counts import verify as linear
    if extra and m==20:extra_linear(m,r,name)
    else:linear(m,[1,r],name,extra)
    E=[(i,m+(i+d)%m,int(d in (1,r))) for i in range(m) for d in (0,2,1,r)]
    @lru_cache(None)
    def key(U):
        return min(tuple(sorted((u//m^f)*m+(s+(1-2*f)*(u%m))%m for u in U))
                   for f in (0,1) for s in range(m))
    Z={}
    den=10**33 if extra else None
    for line in Path(__file__).with_name(name).read_text().splitlines():
        if line.startswith('scale'):
            den=int(line.split()[1])
            continue
        a,s,v=line.split()
        U=tuple(map(int,a.split(','))) if a!='-' else ()
        Z[U,int(s)]=int(v)
    def matrix(t):
        H=[[0]*len(E) for e in E]
        for i,(u,v,c) in enumerate(E):
            F=frozenset((u,v))
            H[i][i]=Z.get((key(F),t-c),0)
            for j,(x,y,d) in enumerate(E[:i]):
                U=F|{x,y}
                if len(U)==4:
                    H[i][j]=H[j][i]=Z.get((key(U),t-c-d),0)
        return H
    if square is None:
        ranks=[psd(matrix(t)) for t in range(m+1)]
        print(name,'integer ranks',ranks,flush=True)
    else:
        t,phase=square
        H=matrix(t)
        a=[phase**i*(1 if j-m==i else -1) if not c else 0 for i,j,c in E]
        q=sum(a[i]*a[j]*x for i,row in enumerate(H) for j,x in enumerate(row))
        assert q<0
        print(name,'level',t,'square',q,'/',den,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("run without -O")
    verify(16,5,'hole_count_missing.txt',(4,-1))
    verify(18,7,'hole_count_extra.txt',(5,1),extra=True)
    verify(16,5,'moment_missing.txt')
    verify(20,9,'moment_extra.txt',extra=True)

