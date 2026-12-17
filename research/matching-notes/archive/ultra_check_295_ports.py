"""Direct odd-field checks for isotropic_cut.md, including boundary M edges."""
from itertools import combinations
from random import Random

p=1009
rng=Random(295)
def zero(m,n):
    return [[0]*n for _ in range(m)]
def unit(m):
    return [[int(i==j) for j in range(m)] for i in range(m)]
def tr(A):
    return [list(v) for v in zip(*A)]
def mul(A,B):
    cols=tr(B)
    return [[sum(x*y for x,y in zip(row,col))%p for col in cols] for row in A]
def scale(a,A):
    return [[(a*x)%p for x in row] for row in A]
def add(*As):
    return [[sum(xx)%p for xx in zip(*rows)] for rows in zip(*As)]
def rowred(A):
    B=[v.copy() for v in A]
    i=0
    piv=[]
    for j in range(len(B[0])):
        h=next((h for h in range(i,len(B)) if B[h][j]),None)
        if h is None:
            continue
        B[i],B[h]=B[h],B[i]
        B[i]=scale(pow(B[i][j],-1,p),[B[i]])[0]
        for k,row in enumerate(B):
            if k!=i and row[j]:
                B[k]=[(x-row[j]*y)%p for x,y in zip(row,B[i])]
        piv.append(j)
        i+=1
        if i==len(B):
            break
    return piv,B
def rank(A):
    return len(rowred(A)[0])
def inv(A):
    m=len(A)
    piv,T=rowred([x+y for x,y in zip(A,unit(m))])
    assert piv==list(range(m))
    return [row[m:] for row in T]
def minor(A,L,R):
    return [[A[i][j] for j in R] for i in L]
def wedge(a,b):
    return [[(x*v-y*u)%p for u,v in zip(a,b)] for x,y in zip(a,b)]

def sample(m,t,full):
    # First m+t vertices are the clique, then triangles and singleton blocks.
    Z=list(range(m+t))
    n=len(Z)
    blocks=[]
    for i in range(m):
        size=3 if i<full else 1
        blocks.append(list(range(n,n+size)))
        n+=size
    F=[J[:2] if len(J)==3 else [i,J[0]] for i,J in enumerate(blocks)]
    K=zero(n,n)
    edges=[]
    def edge(u,v):
        s=rng.choice([-1,1])
        K[u][v]=rng.randrange(1,p)*s%p
        K[v][u]=-K[u][v]%p
        edges.append((u,v,s))
    for i,j in combinations(Z,2):
        edge(i,j)
    for J in blocks:
        for i,j in combinations(J,2):
            edge(i,j)
        for i in Z:
            for j in J:
                edge(i,j)
    R=scale(-1,inv(K))
    H=zero(n,m)
    B=zero(n,m)
    A=zero(len(Z),m)
    f=zero(len(Z),m)
    for i,J in enumerate(blocks):
        if len(J)==3:
            u,v,w=J
            x,y,z=K[u][v],K[u][w],K[v][w]
            r=[z,-y%p,x]
            H[u][i],H[v][i]=-y%p,-z%p
            B[u][i]=pow(z,-1,p)
            assert mul(minor(K,J,J),tr([r]))==zero(3,1)
            for j in Z:
                f[j][i]=K[j][w]
        else:
            r=[1]
            H[i][i]=B[J[0]][i]=f[i][i]=1
        for j in Z:
            A[j][i]=sum(a*K[j][u] for a,u in zip(r,J))%p
    G=mul(R,H)
    Y=mul(tr(H),G)
    rho=mul(tr(B),G)
    T=scale(-1,mul(inv(A[:m]),f[:m]))
    lifts=add(mul(A,T),f)
    assert lifts[:m]==zero(m,m)
    C=lifts[m:]
    assert rank(Y)==rank(C+Y+G[:m+t])==t
    assert rank(C+add(rho,scale(-1,T)))==t
    assert rank([row+extra for row,extra in zip(A,zero(m,t)+unit(t))])==m+t
    assert mul(tr(f),G[:m+t])==Y
    assert all(rank(C+[G[i]])>t for i in range(m+t,n))
    for ids in combinations(range(m),4):
        assert rank(C+[unit(m)[i] for i in ids]+[rho[i] for i in ids])==t+8
    # Project by multiplying by a basis of the right kernel of C.
    piv,Cr=rowred(C)
    free=[j for j in range(m) if j not in piv]
    proj=zero(m,len(free))
    for j,h in enumerate(free):
        proj[h][j]=1
        for i,k in enumerate(piv):
            proj[k][j]=-Cr[i][h]%p
    assert mul(C,proj)==zero(t,len(free))
    counts=[0]*4
    for u,v,s in edges:
        dH=zero(n,m)
        for i,J in enumerate(blocks[:full]):
            a,b,w=J
            if v==w and u in (a,b):
                dH[u][i]=-s%p
            if [u,v]==[a,b]:
                # sigma times the M edge derivative of r=(z,-y,x)
                dr=[[0],[0],[s]]
                assert mul(minor(K,J,J),dr)==[[s*K[a][w]%p],[s*K[b][w]%p],[0]]
                counts[0]+=1
        dK=zero(n,n)
        dK[u][v],dK[v][u]=s,-s
        dG=add(mul(R,mul(dK,G)),mul(R,dH))
        dY=add(mul(tr(H),dG),mul(tr(dH),G))
        expected=scale(-s,wedge(G[u],G[v]))
        for i,(a,b) in enumerate(F):
            alpha=(dH[a][i]*B[b][i]-dH[b][i]*B[a][i])%p
            beta=(H[a][i]*dH[b][i]-H[b][i]*dH[a][i])%p
            if beta:
                counts[1]+=1
            for j in range(m):
                z=(alpha*Y[i][j]+beta*rho[i][j])%p
                expected[i][j]=(expected[i][j]+z)%p
                expected[j][i]=(expected[j][i]-z)%p
        assert expected==dY
        assert mul(tr(proj),mul(dY,proj))==zero(m-t,m-t)
        if u in Z and v not in Z:
            counts[2]+=1
            if [u,v] in F:
                counts[3]+=1
            i=next(i for i,J in enumerate(blocks) if v in J)
            J=blocks[i]
            if len(J)==3:
                a,b,w=J
                du=[K[b][w],-K[a][w],K[a][b]][J.index(v)]
                dt=int(v==w)
            else:
                du,dt=1,0
            term=[s*(du*x+dt*y)%p for x,y in zip(T[i],unit(m)[i])]
            assert mul([term],proj)==mul(scale(s,[G[v]]),proj)
    print((m,t,full),'rank Y',rank(Y),'edges',len(edges),
          'internal M, beta, exits, split M',counts)
if __name__=='__main__':
    for t in [2,4]:
        for h in [0,6,12]:
            sample(12,t,h)
