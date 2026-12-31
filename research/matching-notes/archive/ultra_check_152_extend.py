from itertools import combinations,permutations,product,combinations_with_replacement
from ultra_check_152_families import cross,canon,encode,patterns
import sys
def smaller():
    V=range(4)
    blocks=[S for j in (2,3,4) for S in combinations(V,j)]
    for m in range(1,5):
        seen=set()
        for A in combinations_with_replacement(blocks,m):
            if not all(any(i in a and j in a for a in A)for i,j in combinations(V,2)):continue
            if sum(map(len,A))>13:continue
            for T in patterns(A):
                if T not in seen:
                    print(encode(T))
                    seen.add(T)
        print('contacts',m,'sets',len(seen),file=sys.stderr)
def extend(q):
    orig=((1,2),(-2,3,4),(-4,-2,5),(-1,-5,-3))
    for f in range(max(q,1),min(5+q,5)+1):
        count=0
        for v in combinations(range(1,6),f-q):
            for op in product((1,-1),repeat=len(v)):
                for e in permutations([x*s for x,s in zip(v,op)]+list(range(6,6+q))):
                    if q==2 and e.index(6)>e.index(7):continue
                    for old in product(range(4),repeat=q):
                        if q==2 and old[0]==old[1]:continue
                        if not all(cross(orig[i],e) for i in range(4) if i not in old):continue
                        W=[[a] for a in orig]
                        for j,i in enumerate(old):
                            a=orig[i]
                            W[i]=[a[:t]+(y,)+a[t:] for t in range(len(a)+1) for y in (6+j,-6-j) if cross(a[:t]+(y,)+a[t:],e)]
                        for T in product(*W):
                            for i in range(4):
                                print(encode(T[:i]+(e,)+T[i:]))
                                count+=1
        print(q,'length',f,'total',count,file=sys.stderr)
if __name__=='__main__':
    if sys.argv[1]=='small':smaller()
    else:extend(int(sys.argv[1]))
