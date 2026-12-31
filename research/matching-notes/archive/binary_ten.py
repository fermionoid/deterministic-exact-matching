"""A half-length instance with a zero sum needing ten exceptions for the given pairing."""
from itertools import combinations
from collections import Counter
from binary_middle import affine_rank, xor, Basis

rows = [
    '0110101001', '0001010100', '0101100100', '0110011000', '0100011100',
    '0100100000', '0111000100', '0110101001', '0001010001', '0001010010',
]
q=[0]*7+[1,2,2]
h=len(q)
v=[1<<i for i in range(h-1)]+[(1<<(h-1))-1]
u=[(q[j]<<(h-1))^xor(v[i] for i in range(h) if rows[i][j]=='1') for j in range(h)]
x=[c for i in range(h) for c in (u[i],u[i]^v[i])]
y=xor(u)^(1<<(h-1))
assert len(Basis(v))==h-1 and affine_rank(x)==h+1 and not xor(x)
print("x",x,"y",y,"d",affine_rank(x))
hist=Counter()
for s in range(2,h+1,2):
    for I in combinations(range(h),s):
        if xor(q[j] for j in I)!=1: continue
        a=[xor(int(rows[i][j]) for j in I) for i in I]
        hist[s,sum(a)*2==s]+=1
print(hist)
assert hist[h,True]==1 and not any(hist[s,True] for s in range(h))
solutions=Counter()
for S in combinations(range(2*h),h):
    if xor(x[i] for i in S)==y:
        print(S)
        solutions[h-sum((2*i in S)^(2*i+1 in S) for i in range(h))]+=1
assert solutions=={h:2}
