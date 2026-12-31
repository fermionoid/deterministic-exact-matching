"""Check the formal lift using A(t)V(t)=0 with a fixed identity submatrix of V.
Avoid a change to the kernel basis and avoid computing the Schur complement inverse.
"""
from itertools import combinations

def zeros(n,m):return [[0]*m for _ in range(n)]


def run(p,K,singletons=False):
    if singletons:
        B=[[i] for i in range(4)]
        H=[]
        internal=[]
    else:
        B=[[0,1,2],[3,4,5],[6],[7,8,9]]
        H=[10,11]
        internal=[(0,1),(1,2),(0,2),(3,4),(4,5),(7,8),(7,9),(8,9),(10,11)]
    R=[x[0] for x in B]
    n=sum(map(len,B))+len(H);r=len(R)
    J=[j for j in range(n) if j not in R]
    pairs=list(combinations(range(r),2))
    edges=list(internal)
    piv=[]
    aux=[]
    for i,j in pairs:
        piv.append(len(edges));edges.append((B[i][0],B[j][0]))
        aux.append(len(edges));edges.append((B[i][-1],B[j][-1]))
    if not singletons:
        for u in range(10):
            for v in H:
                if (u+v)%3!=0:edges.append((u,v))
        edges.extend([(4,6),(4,9),(0,6),(0,3),(1,6),(1,8),(2,5)])
    vals=[[0]*(K+1) for _ in edges]
    for i,s in enumerate(vals):
        if i<len(internal):s[0]=1
        elif i in aux:s[1]=1
        elif i not in piv:s[2]=1

    def mat(t):
        M=zeros(n,n)
        for c,(i,j) in zip(vals,edges):
            M[i][j]=(M[i][j]+c[t])%p
            M[j][i]=(-M[i][j])%p
        return M
    A=[mat(t) for t in range(K+1)]
    V=[]
    def coeff(k):
        Rhs=zeros(n,r)
        for t in range(1,k+1):
            for i in range(n):
                for j,a in enumerate(A[t][i]):
                    if a:
                        for b in range(r):Rhs[i][b]-=a*V[k-t][j][b]
        Z=zeros(n,r)
        if k==0:
            for b,i in enumerate(R):Z[i][b]=1
        # Solve the non-root rows directly at this order.
        M=[[A[0][i][j] for j in J]+[(Rhs[i][b]-(A[0][i][R[b]] if not k else 0))%p
                                    for b in range(r)] for i in J]
        for b in range(len(J)):
            h=next(j for j in range(b,len(J)) if M[j][b])
            M[h],M[b]=M[b],M[h]
            inv=pow(M[b][b],-1,p)
            M[b]=[inv*x%p for x in M[b]]
            for i in range(len(J)):
                if i!=b:
                    M[i]=[(x-M[i][b]*y)%p for x,y in zip(M[i],M[b])]
        for a,i in enumerate(J):Z[i]=M[a][-r:]
        R0=[[(sum(A[0][i][j]*Z[j][b] for j in range(n))-Rhs[i][b])%p for b in range(r)] for i in R]
        assert all(not R0[i][i] for i in range(r))
        assert all((R0[i][j]+R0[j][i])%p==0 for i,j in pairs)
        return Z,[R0[i][j] for i,j in pairs]

    for k in range(K+1):
        z,res=coeff(k)
        if k:
            ans=[]
            for m,e in enumerate(piv):
                vals[e][k]=1
                A[k]=mat(k)
                _,trial=coeff(k)
                jac=[(x-y)%p for x,y in zip(trial,res)]
                assert jac[m] and sum(t!=0 for t in jac)==1
                ans.append((-res[m]*pow(jac[m],-1,p))%p)
                vals[e][k]=0
            for e,t in zip(piv,ans):vals[e][k]=t
            A[k]=mat(k)
            z,res=coeff(k)
        assert not any(res)
        V.append(z)
        assert all(sum(A[t][i][j]*V[k-t][j][b] for t in range(k+1) for j in range(n))%p==0
                   for i in range(n) for b in range(r))
    assert all(any(x) for x in vals)
    assert all(vals[e][1]!=0 for e in piv)
    print('p, n, through power, nonzero terms per pivot',p,n,K,[sum(y!=0 for y in vals[e]) for e in piv])


if __name__=='__main__':
    for p in [2,3,5,7]:
        for mode in (False,True):run(p,12,mode)
