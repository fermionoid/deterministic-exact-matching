"""Meet-in-the-middle search for a single alternating cycle with equal gap multisets."""
from itertools import combinations, permutations
from collections import defaultdict


def sign(P):
    return sum(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(P,2))%2


def cross(R,B):
    r=set(sum(R,()))
    b=set(sum(B,()))
    if len(r)!=2*len(R) or len(b)!=2*len(B):return
    return tuple(sorted(r-b)),tuple(sorted(b-r))


def check(R,B):
    if cross(R,B)!=((),()) or sign(R)==sign(B) or set(R)&set(B):return False
    v={R[0][0]}
    for i in range(len(R)):
        for e in R+B:
            if v.intersection(e):v.update(e)
    return len(v)==2*len(R)


def find(n,power):
    d=defaultdict(list)
    for i,j in combinations(range(n),2):d[j**power-i**power].append((i,j))
    same=[(r,b) for L in d.values() for r,b in permutations(L,2)]
    seen=defaultdict(list)
    for r,b in same:seen[cross((r,),(b,))].append(((r,),(b,)))
    for (r,b),(x,y) in combinations(same,2):
        R=(r,x);B=(b,y)
        k=cross(R,B)
        if not k or r==y or x==b:continue
        for Q,A in seen[k[::-1]]:
            if check(R+Q,B+A):
                return sorted(R+Q),sorted(B+A)
        seen[k].append((R,B))


if __name__=='__main__':
    for power in (1,2):
        for n in range(6,46):
            x=find(n,power)
            if x:
                print(power,n,x)
                break
