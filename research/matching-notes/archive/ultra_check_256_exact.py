"""Independent circuit builder and exact rational checks for anchored_switch.
No calls to any program under review. Use Fraction even for matrix inversion.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from random import Random
import sys

def elim(M,nn,full=False):
    # M is a list of row dictionaries. Pass the number of coefficient columns
    # separate from possible simultaneous right-hand sides.
    a=[dict(row) for row in M]
    top=0
    for col in range(nn):
        idx=next((i for i in range(top,len(a)) if a[i].get(col)),None)
        if idx is None:continue
        a[top],a[idx]=a[idx],a[top]
        row=a[top];piv=F(row[col])
        norm={j:v/piv for j,v in row.items() if v}
        a[top]=norm
        for i in range(0 if full else top+1,len(a)):
            if i==top or not a[i].get(col):continue
            z=a[i][col]
            for j,v in norm.items():
                w=a[i].get(j,0)-z*v
                if w:a[i][j]=w
                else:a[i].pop(j,None)
        top+=1
    return nn-top,a

def principal_null(M,idx):
    return elim([{j:M[u][v] for j,v in enumerate(idx) if M[u][v]}
                 for u in idx],len(idx))[0]

def pair_Schur(A,U,V,pairs):
    """V^T A^{-1}U plus either -J or the identity."""
    n=len(A)
    aug=[r.copy() for r in A]
    for j,c in enumerate(U):
        for u,val in c.items():aug[u][n+j]=F(val)
    null,T=elim(aug,n,True)
    assert null==0
    ans=[[sum(c[u]*T[u].get(n+j,0) for u in c) for j in range(len(U))] for c in V]
    for i,row in enumerate(ans):
        if pairs:row[i^1]+=1 if i%2 else -1
        else:row[i]+=1
    if pairs:
        assert all(r[j]==-ans[j][i] for i,r in enumerate(ans) for j in range(len(r)))
    return ans

def insert(A,u,v,q):
    assert u!=v and v not in A[u]
    A[u][v]=q
    A[v][u]=-q

def allpm(n,edges,r):
    return {subset for subset in combinations(range(len(edges)),n)
            if sum(edges[i][2] for i in subset)==r and
            len({v for i in subset for v in edges[i][:2]})==2*n}

def exp(e):return F(2)**e

def audit(name,n,edges,r,sides=None,seed=11,limit=128):
    rand=Random(seed)
    m=len(edges); sz=2*m
    target=allpm(n,edges,r)
    ports=[v for e in edges for v in e[:2]]
    groups=[[j for j,v in enumerate(ports) if i==v] for i in range(2*n)]
    for g in groups:rand.shuffle(g)
    plus={g[0] for g in groups}
    chan=[sides[v] for v in ports] if sides else [0]*sz
    if sides:
        assert all(chan[2*j]!=chan[2*j+1] for j in range(m))

    L=[]
    def add(g):
        for k in reversed(range(1,len(g))):
            for j in range(k):L.append((g[j],g[j+1]))
    for g in groups:add(g)
    Q=[]
    for positive in (True,False):
        pool=[j for j in range(sz) if (j in plus)==positive]
        rand.shuffle(pool)
        if sides:
            left=[i for i in pool if not chan[i]]
            right=[i for i in pool if chan[i]]
            assert len(left)==len(right)
            Q.extend(zip(left,right))
            add(left);add(right)
        else:
            Q.extend(zip(pool[::2],pool[1::2]))
            add(pool)
    k=len(L)
    if k%2==0:L.append(None)
    last=len(L)*sz;N=last+sz
    a=m+1;T=(n-1)*a+r;b=n*a+m+1
    Psign=[rand.choice((-1,1)) for _ in edges]
    Qsign=[rand.choice((-1,1)) for _ in Q]
    def make(bits,reverse):
        # Build every physical wire directly from this setting.
        A=[{} for _ in range(N)]
        for j,e in enumerate(edges):insert(A,2*j,2*j+1,Psign[j]*exp(e[2]))
        for j,(u,v) in enumerate(Q):
            val=Qsign[j]*exp(-T if j==0 else a if j<n else b)
            if reverse and j==0:val=-val
            insert(A,last+u,last+v,val)
        for t,sw in enumerate(L):
            nxt=list(range(sz))
            if sw and bits>>t&1:
                x,y=sw
                nxt[x],nxt[y]=nxt[y],nxt[x]
            for j,i in enumerate(nxt):insert(A,t*sz+j,(t+1)*sz+i,F(1))
        return A

    base=0
    A0=make(0,0)
    if elim(A0,N)[0]:
        base=1
        A0=make(0,1)
    D=[]
    for t,(u,v) in enumerate(L[:k]):
        D.extend([{t*sz+u:1,t*sz+v:-1},{(t+1)*sz+u:-1,(t+1)*sz+v:1}])
    i,j=Q[0]
    D.extend([{last+i:1},{last+j:-2*A0[last+i][last+j]}])
    H=pair_Schur(A0,D,D,True)
    if sides:
        color=[chan[j%sz]^((j//sz)%2) for j in range(N)]
        assert all(color[u]!=color[v] for u,row in enumerate(A0) for v in row)
        lr=[{v:i for i,v in enumerate(z for z in range(N) if color[z]==c)} for c in (0,1)]
        left,right=lr
        B0=[{right[j]:v for j,v in A0[i].items()} for i in left]
        U=[];V=[]
        for u,v in zip(D[::2],D[1::2]):
            if next(iter(u)) not in left:u,v=v,{j:-a for j,a in u.items()}
            U.append({left[i]:z for i,z in u.items()})
            V.append({right[i]:z for i,z in v.items()})
        G=pair_Schur(B0,U,V,False)
    # When too large to exhaust: retain both marker senses for each sample.
    full=(1<<k)<=limit
    patterns=range(1<<k) if full else sorted({0,(1<<k)-1}|{rand.randrange(1<<k) for _ in range(limit)})
    found=set()
    two=set()
    counts=Counter()
    for bits in patterns:
        zcount=0
        for rev in [0,1]:
            idx=[i for i in range(k) if bits>>i&1]+([k] if rev else [])
            A=make(bits,base^rev)
            changes=[row.copy() for row in A0]
            for i in idx:
                for u,v in [D[2*i:2*i+2]]:
                    for x,s in u.items():
                        for y,t in v.items():
                            changes[x][y]=changes[x].get(y,0)+s*t
                            changes[y][x]=changes[y].get(x,0)-s*t
            assert A==[{j:q for j,q in w.items() if q} for w in changes]
            # Traverse undirected components of the realized two-factor,
            # independently of matrix ranks and of any expected solution.
            unseen=set(range(N)); parts=[]
            while unseen:
                start=unseen.pop()
                stack=[start]; C={start}
                while stack:
                    x=stack.pop()
                    assert len(A[x])==2
                    for y in A[x]:
                        if y in unseen:
                            unseen.remove(y);stack.append(y);C.add(y)
                I=tuple(i for i in range(m) if 2*i in C)
                O=[j for j,(x,y) in enumerate(Q) if last+x in C]
                assert len(C)%2==0 and len(I)==len(O)>0
                total=sum(edges[i][2] for i in I)+sum(-T if j==0 else a if j<n else b for j in O)
                if 0 not in O: assert total>0
                else:
                    anchor=I
                    anchored=(total==0)
                    if anchored:
                        assert I in target and len(O)==n and max(O)<n
                parts.append(C)
            na=elim(A,N)[0]
            nh=principal_null(H,[z for i in idx for z in (2*i,2*i+1)])
            assert na==nh and na in (0,2)
            if sides:
                B=[{right[j]:z for j,z in A[i].items()} for i in left]
                assert 2*elim(B,N//2)[0]==na==2*principal_null(G,idx)
            if na:
                assert anchored
                zcount+=1;found.add(anchor)
                if len(parts)==1+int(m>n):two.add(anchor)
            counts['states']+=1
        assert zcount==int(anchored)
        counts['singular']+=zcount
    if full:assert target==found==two
    return (name,r,N,k,base,'all' if full else 'sample',len(target),len(found),len(two),counts['states'],counts['singular'])


if __name__=='__main__':
    E=[
        ('blue',1,[(0,1,0)],[0,1]),
        ('red',1,[(0,1,1)],[0,1]),
        ('parallel',1,[(0,1,0),(1,0,1)],[0,1]),
        ('perfect',2,[(0,1,0),(2,3,1)],[1,0,0,1]),
        ('four-path',2,[(0,1,1),(1,2,0),(2,3,1)],[0,1,0,1]),
        ('star',2,[(0,1,0),(2,0,1),(0,3,0)],None),
        ('square',2,[(0,1,0),(1,2,1),(2,3,0),(0,3,1)],[0,1,0,1]),
        ('supplement',2,[(0,1,1),(2,3,0),(2,3,0)],[0,1,0,1]),
        ('triangle-tail',2,[(0,1,1),(1,2,0),(0,2,1),(2,3,0)],None),
    ]
    print('instance target N switches base mode real-pms found with-1-or-2 states singular')
    agg=Counter()
    for name,n,ed,sides in E:
        for col in ([None,sides] if sides else [None]):
            for r in range(n+1):
                lim=1024 if len(ed)<4 or col else 10
                result=audit(name+('-B' if col else '-A'),n,ed,r,col,11+r,limit=lim)
                print(*result,flush=True)
                key=result[5]
                agg[key,'instances']+=1
                agg[key,'states']+=result[-2]
                agg[key,'singular']+=result[-1]
                agg[key,'base changed']+=result[4]
    print(agg)

