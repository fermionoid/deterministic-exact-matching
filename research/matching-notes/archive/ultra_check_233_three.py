"""Integer verification on the 48-cell simple word. No use of a mainline program."""
from collections import Counter
from itertools import combinations
from math import prod

P={j for j in range(48) if (j%16).bit_count()%2==0}
B={5,44}|{v for j in [0,6,9,10,12] for v in [j,47-j]}
C=P-B
D={v for j in [1,2,4] for v in [j,47-j]}
assert not P&D and B<=P
assert [len(g) for g in (B,C,D)]==[12,12,6]
assert [sum(g) for g in (B,C,D)]==[284,280,141]
def block(j):
    ends=(3,5,4) if j in B else (4,3,5) if j in C else (5,3,4) if j in D else (3,4,5)
    return [(6*j+x,6*j+y) for x,y in enumerate(ends)]
e=sum((block(j) for j in range(48)),[])
assert all(b>a+1 for a,b in e)
assert sorted(u for edge in e for u in edge)==list(range(288))
count=Counter()
for U in combinations(range(144),3):
    v=sorted(u for i in U for u in e[i])
    if all(y==x+1 for x,y in zip(v[::2],v[1::2])):
        j=U[0]//3
        assert U==(3*j,3*j+1,3*j+2)
        count[j]+=1
assert count==Counter(range(48))
def prodpoly(zeros):
    a=[1]
    for x in zeros:
        a=[v-x*w for v,w in zip([0]+a,a+[0])]
    return a
for mode in (0,1):
    top=[0]*4
    second=[0]*3
    for j in range(48):
        edges=block(j)
        sign=(-1)**sum(a<c<b<d for (a,b),(c,d) in combinations(edges,2))
        assert sign==(1 if j in P else -1)
        keys=[v[mode] for v in edges]
        for h,v in enumerate(prodpoly(keys)):top[h]+=sign*v
        for i,(a,b) in enumerate(edges):
            w=sum(a<=k<b for k in (6*j,6*j+2,6*j+4))
            for h,v in enumerate(prodpoly(keys[:i]+keys[i+1:])):second[h]-=sign*w*v
    assert not any(top+second)
    # At the key of physical edge 0 in the first cell this edge covers
    # exactly two cuts. In the lambda coefficient only their product
    # contributes to the residue after multiplication by the common D.
    z=e[0][mode]
    assert [j for j in (0,2,4) if e[0][0]<=j<e[0][1]]==[0,2]
    residue=prod(z-e[i][mode] for i in (1,2))
    assert residue==2
    print(mode,top,second,"pole",z,"residue",residue)

