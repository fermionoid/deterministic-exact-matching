"""Check a strictly stronger, unclaimed condition against both lifted tables."""
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run with assertions')
ROOT=Path(__file__).resolve().parent


def attack(m,filename,t,h,chosen,expected):
    lines=(ROOT/filename).read_text().splitlines()
    N=int(lines[0].split()[1])
    rows={}
    for r in lines[1:]:
        S,a,z=r.split()
        U=tuple(map(int,S.split(','))) if S!='-' else ()
        rows[U,int(a)]=int(z)
    def lookup(edges):
        u=[i for i,j in edges]
        v=[j for i,j in edges]
        if len(set(u))!=len(u) or len(set(v))!=len(v):
            return 0
        images=[]
        for d in range(m):
            images.append(tuple(sorted([(i+d)%m for i in u]+[m+(j+d)%m for j in v])))
            images.append(tuple(sorted([(d-j)%m for j in v]+[m+(d-i)%m for i in u])))
        return rows.get((min(images),t-len(edges)),0)
    assert all((j-i)%m in (1,(5 if m==16 else 9)) for i,j in chosen)
    Z=lookup([])
    X=sum(lookup([e]) for e in chosen)
    Y=X+2*sum(lookup([e,f]) for e,f in combinations(chosen,2))
    gap=Y-(2*h+1)*X+h*(h+1)*Z
    assert gap<0 and Fraction(gap,N)==expected(N)
    for k in [2,3,8,17]:
        L=k+5
        b=2*L-2
        T=(t+1)*L-1
        assert [i for i in range(m+1) if 0<=T-i*L<=b]==[t]
        assert gap*N**4*comb(b,L-1)<0
    print('m,t,h; unnormalized old numerators Z,X,Y,gap',m,t,h,Z,X,Y,gap)


if __name__=='__main__':
    attack(16,'moment_missing.txt',12,1,[(i,i+5) for i in range(4)],
           lambda n:Fraction(-19059516649499995320122880,n))
    attack(20,'moment_extra.txt',9,4,[(i,(i+d)%20) for i in range(0,20,2) for d in (1,9)],
           lambda n:Fraction(-5,2))
