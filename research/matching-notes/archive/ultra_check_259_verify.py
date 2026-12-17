"""Self-contained integer verification; edge and slot labels start at zero.
Each nonempty cell below is <slot><four entries of a column vector>.
"""
from itertools import combinations,permutations,product
from collections import Counter
table=[
    '3000+ 4++00 . 100+0 2+-00 .',
    '. 5+--+ 30+-0 . 0++++ 1+00-',
    '5+0+0 . 4+--- 00+0- . 2++-+',
    '10+00 200++ . 3+000 400+- .',
    '. 0+-+- 1+00+ . 5++-- 30++0',
    '0+0-0 . 2+++- 50+0+ . 4+-++',
]

def sign(c):return {'0':0,'+':1,'-':-1}[c]
def red(x,y):return (x<3)!=(y<3)
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def edge(x,y):return (y-x)%3 in (0,1)
def shift(x,s):return 3*(x//3)+(x+s)%3
def spectrum(E):
    return Counter(sum(red(i,j) for i,j in enumerate(p))
        for p in permutations(range(6)) if all((i,j) in E for i,j in enumerate(p)))

def parse():
    rows=[s.split() for s in table]
    assert len(rows)==6 and all(len(r)==6 for r in rows)
    A={}
    for i,j in product(range(6),repeat=2):
        w=rows[i][j]
        assert (w!='.')==edge(i,j)
        if w=='.':continue
        k=int(w[0]);u=tuple(map(sign,w[1:]))
        assert len(u)==4 and dot(u,u) in (1,2,4)
        assert k in range(6) and (k<3)==red(i,j)
        A[i,j,k]=u
    return A

def check(A,dim,E,rank):
    assert all((i,j) in E and (k<3)==red(i,j) for i,j,k in A)
    assert all(len(us)==rank for us in A.values())
    if rank and dim>4:assert len(A)==len(E)*3
    # Each rank-one primitive P is represented by 4P, with integer entries.
    # For rank two in dimension 36, the two rays at the same index are orthogonal.
    for axis,j in product(range(3),range(6)):
        family=[u for key,us in A.items() if key[axis]==j for u in us]
        assert len(family)==dim
        assert all(dot(u,v)==0 for u,v in combinations(family,2))
        for i,t in product(range(dim),repeat=2):
            assert sum((4//dot(v,v))*v[i]*v[t] for v in family)==4*(i==t)
    print('dim, edges, nonzero, rank, spectrum:',dim,len(E),len(A),rank,dict(sorted(spectrum(E).items())))

def lift(A,complete):
    R={}
    cases=list(product(range(3 if complete else 1),range(3)))
    for idx,(b,s) in enumerate(cases):
        for (x,y,j),v in A.items():
            key=(x,shift(y,b),shift(j,s))
            w=(0,)*(4*idx)+v+(0,)*(4*(len(cases)-idx-1))
            R.setdefault(key,[]).append(w)
    return R

if __name__=='__main__':
    A=parse()
    E={(x,y) for x,y,k in A}
    assert len(E)==len(A)==24
    assert spectrum(E)=={0:4,2:36,4:36,6:4}
    assert all(len({key[j] for key in A if key[i]==x})==4
               for x in range(6) for i,j in permutations(range(3),2))
    u,v=A[0,0,3],A[1,1,5]
    assert 0<dot(u,v)**2<dot(u,u)*dot(v,v)
    check({key:[v] for key,v in A.items()},4,E,1)
    check(lift(A,False),12,E,1)
    check(lift(A,True),36,set(product(range(6),repeat=2)),2)

