"""Build full pulse matrices, including the last block, and check ranks exactly."""
from fractions import Fraction
from itertools import combinations


def cycle(C):
    D=len(C)
    R=[[0]*D for _ in C]
    for i,j in zip(C,C[1:]+C[:1]):
        R[i][j]=1
        R[j][i]=-1
    return R


def layer(C,d):
    E=[{u,v} for u,v in zip(C,C[1:]+C[:1])]
    return {frozenset().union(*F) for F in combinations(E,d)
            if len(frozenset().union(*F))==2*d}


def table(C,Droot,omit,values):
    D=len(C[0])
    m=D//2
    A,B=map(cycle,C)
    allowed=[s for s in range(m+1) if s!=omit]
    R=[[0]*(D*D+len(allowed)) for _ in range(D*(D+1))]
    for h in range(D):
        X=values[h]
        transfer=A if h%2 else B
        for j in range(D):
            R[h*D+j][h*D+j]=1
            for i in range(D):
                R[(h+1)*D+i][h*D+j]=-transfer[i][j]*X[j]
    for k,s in enumerate(allowed):
        R[2*s*D+Droot][D*D+k]=-1
    return R


def rank(R,field=0,scale=False,D=None,values=None):
    # Field 0 = Q, 2 = F_2, 4 = F_2[z]/(z^2+z+1), represented by 2=z.
    if field==4:
        add=lambda a,b:a^b
        neg=lambda x:x
        prod=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
        mul=lambda a,b:prod[a][b]
        inv=lambda x:(0,1,3,2)[x]
        enc=lambda x:abs(x)
    elif field==2:
        add=lambda a,b:a^b
        neg=lambda x:x
        mul=lambda a,b:a&b
        inv=lambda x:x
        enc=lambda x:x%2
    else:
        add=lambda a,b:a+b
        neg=lambda x:-x
        mul=lambda a,b:a*b
        inv=lambda x:1/x
        enc=Fraction
    piv={}
    for k,col in enumerate(zip(*R)):
        v=[enc(x) for x in col]
        if scale and k<D*D:
            z=enc(values[k//D][k%D])
            assert z
            v=[mul(neg(inv(z)),x) for x in v]
            assert all(v[i] in [0,enc(1),enc(-1)] for i in range(len(v)) if i!=k)
        for j in range(len(v)):
            if not v[j]:continue
            if j not in piv:
                z=inv(v[j])
                piv[j]=[mul(z,a) for a in v]
                break
            b=neg(v[j])
            v=[add(x,mul(b,y)) for x,y in zip(v,piv[j])]
    return len(piv)


def symbolic():
    # Polynomials as low-to-high coefficient lists. X_even=I, X_odd diag(z,1,z,1,1).
    A=cycle(list(range(5)))
    B=cycle([0,2,4,1,3])
    v=[[1,0,0]]+[[0,0,0] for _ in range(4)]
    V=[]
    for t in range(5):
        if t%2:
            for j in (0,2):
                assert v[j][2]==0
                v[j]=[0]+v[j][:2]
        H=A if t%2 else B
        v=[[sum(row[j]*v[j][h] for j in range(5)) for h in range(3)] for row in H]
        if t%2==0:
            V.append(v[:])
    assert V[2][4]==[1,-2,1]
    assert V[1][0]==[1,-1,0] and V[2][0]==[0,0,0]
    print('columns in order a_2,a_1,a_0 (each entry is a polynomial)')
    for row in zip(*V):print(*row)


def main():
    symbolic()
    D=5
    C=(list(range(D)),[0,2,4,1,3])
    assert not layer(C[0],1)&layer(C[1],1)
    for field,z in [(0,2),(2,0),(4,2)]:
        const=[[1]*D]*D
        two=[[1]*D if h%2==0 else [z,1,z,1,1] for h in range(D)]
        a=[]
        for vals in (const,two):
            ranks=[]
            for omit in (None,0,1,2):
                R=table(C,0,omit,vals)
                assert len(R)==30 and len(R[0])==27+(omit is None)
                n=rank(R,field)
                if field!=2:
                    assert rank(R,field,True,D,vals)==n
                ranks.append(n)
            a.append(ranks)
        assert a[0]==([27,27,26,27] if field==0 else [26,26,26,26])
        assert a[1]==[28,27,27,27]
        print("D=5, field",field,"shared / split (all, omit 0, omit 1, omit 2)",a)

    D=7
    C=(list(range(D)),[0,2,5,1,3,6,4])
    counts=[len(layer(C[0],j)&layer(C[1],j)) for j in range(4)]
    assert counts==[1,0,6,7]
    ranks=[rank(table(C,i,2,[[1]*D]*D),2) for i in range(D)]
    assert max(ranks)<D*D+3
    print("D=7 counts",counts,"F2 all ones omit 2, ranks by root",ranks)


if __name__=="__main__":
    main()

