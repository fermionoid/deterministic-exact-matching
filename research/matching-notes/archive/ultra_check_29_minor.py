"""A separate certificate. Assemble coefficients by multiplying each basis
matrix against each allowed edge in the two possible orders. Use exact fractions.
"""
from fractions import Fraction as F
from itertools import combinations

E=[
 (0,1,1),(1,2,0),(3,4,1),(4,5,0),(5,6,1),(6,7,0),(7,8,1),
 (8,9,0),(9,10,1),(10,11,0),(11,12,1),(12,13,0),(0,7,0),(2,7,1),
 (0,3,0),(2,3,0),(2,5,0),(0,11,0),(0,13,0),(0,13,1),(2,13,1)
]
I=((1,0),(0,1))
Z=((1,0),(0,-1))
X=((0,1),(1,0))
O=((0,0),(0,0))


def neg(B):return tuple(tuple(-x for x in r) for r in B)


def D(V):
    n=14;d=len(V[0])
    rows={(i,j,c):[{} for _ in range(d)] for c in [0,1]
          for i,j in combinations(range(n),2) if (i,j,c) not in E}
    fromrow=[[] for _ in range(n)]
    for (i,j,c),B in zip(E,V):
        fromrow[i].append((j,c,B))
        fromrow[j].append((i,c,neg(B)))
    # Apply e_ts. Right multiplication puts column t into column s.
    # Left multiplication by its transpose puts row t into row s.
    for t in range(n):
        for s in range(n):
            for u,c,B in fromrow[t]:
                if u==s:continue
                a,b=sorted((u,s))
                if (a,b,c) not in rows:continue
                block=B if s<u else neg(B)
                for l,r in enumerate(block):
                    for h,v in enumerate(r):
                        if v:
                            j=(n*t+s)*d+h
                            target=rows[a,b,c][l]
                            assert j not in target
                            target[j]=F(v)
    return [r for block in rows.values() for r in block]


def echelon(A):
    piv={};det=F(1)
    for row in A:
        row=row.copy()
        while row:
            j=min(row);t=row[j]
            if j not in piv:
                det*=t
                piv[j]={x:w/t for x,w in row.items()}
                break
            for x,w in piv[j].items():
                z=row.get(x,0)-t*w
                if z:row[x]=z
                else:row.pop(x,None)
    return list(piv),det


OMIT={0,15,30,45,60,75,84,90,105,120,135,140,150,165,169,171,173,175,
      177,179,180,181,182,183,184,185,186,188,189,190,191,192,193,194,195}


def certify(name,B,want):
    A=D(B)
    assert len(A)==322 and 2*(196-len(OMIT))==322
    A=[{i:x for i,x in r.items() if i//2 not in OMIT} for r in A]
    J,d=echelon(A)
    assert len(J)==322
    d*=(-1)**sum(a>b for a,b in combinations(J,2))
    print(name,'rank',len(J),'det sorted minor',d)
    assert d==want


if __name__=='__main__':
    s=[((1,),)]*12+[((0,),)]*9
    s[14]=((1,),);s[20]=((-1,),)
    assert len(echelon(D(s))[0])==160
    a=[neg(X),neg(Z)]+[I]*10+[O]*9
    a[14]=I;a[20]=neg(I)
    certify('cycle only',a,4)
    certify('all nonzero',[X,Z]+[I]*19,1768)
    positive=[((2,1),(1,2)),((3,1),(1,2))]+[((2,1),(1,1))]*19
    certify('all positive definite',positive,192421315546875000)
