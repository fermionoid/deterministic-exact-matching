"""Independent checks for the finite-field lower bound in ultra_review_294.md."""
from itertools import combinations
from math import comb
from random import Random

p=19
Z=(0,0)
U=(1,0)
I=(0,1)
def mul(x,y):
    a,b=x
    c,d=y
    return (a*c-b*d)%p,(a*d+b*c)%p

def sub(x,y):
    return (x[0]-y[0])%p,(x[1]-y[1])%p

def inv(x):
    a,b=x
    t=pow(a*a+b*b,-1,p)
    return a*t%p,-b*t%p

def det(x,y):
    return sub(mul(x[0],y[1]),mul(x[1],y[0]))

def block(x,y):
    a,b=inv(det(x,y))
    return ((2*a%p,-2*b%p),(-2*b%p,-2*a%p))

def rankp(rows):
    i=0
    for j in range(len(rows[0])):
        t=next((h for h in range(i,len(rows)) if rows[h][j]),None)
        if t is None:
            continue
        rows[i],rows[t]=rows[t],rows[i]
        c=pow(rows[i][j],-1,p)
        pivot=[c*x%p for x in rows[i][j:]]
        for h in range(i+1,len(rows)):
            x=rows[h][j]
            if x:
                rows[h][j:]=[(a-x*b)%p for a,b in zip(rows[h][j:],pivot)]
        i+=1
    return i

def test(A,B):
    # A missing point gives a projective coordinate over the same quadratic field.
    used=set(A+B)
    other=next((x for x in points if x not in used),None)
    aux=next(x for x in points if x!=other)
    c=lambda x:det(x,other)
    s=lambda x:mul(det(x,aux),inv(c(x)))
    # det(x,aux) det(y,other)-det(y,aux) det(x,other) = det(x,y) det(aux,other).
    rows=[]
    for x in A:
        row=[[],[]]
        for y in B:
            T=block(x,y)
            for i in range(2):
                row[i].extend(T[i])
            if other is None:
                continue
            diff=sub(s(x),s(y))
            assert diff!=Z
            proj=[mul(diff,mul((T[0][j],-T[1][j]),((p+1)//2,0))) for j in range(2)]
            factor=mul(det(aux,other),inv(mul(c(x),c(y))))
            assert proj==[factor,mul(I,factor)] and factor!=Z
        rows.extend(row)
    r=rankp(rows)
    assert r==2*len(A)
    return r

def valid(d,L):
    e=L*L-2*L
    w=(3*d+4)*L
    return comb(2*L*L+w,w)*4**e<5**e

assert pow(7,3,p)==1 and 7!=1 and pow(p-1,(p-1)//2,p)==p-1
L=next(a for a in range(3,200) if valid(1,a))
assert L==152
points=[((a,b),U) for a in range(p) for b in range(p)]+[(U,Z)]
for x,y in combinations(points,2):
    T=block(x,y)
    assert block(y,x)==tuple(tuple(-T[j][i]%p for j in range(2)) for i in range(2))
print('L',L,'points',len(points),'block pairs',comb(len(points),2))
r=Random(294)
r.shuffle(points)
print('equal batches 181 separated, cross rank',test(points[:181],points[181:]))
sublist=points[:2*L-1]+[(U,Z)] if (U,Z) not in points[:2*L-1] else points[:2*L]
print('equal batches 152 interleaved incl infinity, cross rank',test(sublist[::2],sublist[1::2]))
print('projected difference rank 1 via entrywise nonzero factorization for the 152+152 test')
