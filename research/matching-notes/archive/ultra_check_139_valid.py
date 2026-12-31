"""Check the repaired predicate by direct odd gaps on the complementary labels."""
from itertools import combinations
from math import gcd
from winding_pack import valid

def direct(n,s,C):
    for a in (1,s):
        w=[j for j in range(n) if (j*a)%n not in C]
        if any((y-x)%2==0 for x,y in zip(w,w[1:]+[w[0]+n])):return False
    return True

class Index:
    def __init__(self,x):self.x=x
    def __index__(self):return self.x

if __name__=='__main__':
    bad=[(5,1,1,{5,6}),(5,1,2,[0,1,0,1]),(5,1,1,[0,-1]),
        (5,1,1,[0,1.0]),(5,1,1,["0","1"]),(5,2,1,[0,1]),
        (9,3,0,[]),(2,1,0,[]),(6,1,0,[]),(5,1,3,[0,1,2,3,4]),
        (5,1,-1,[]),(5,1,0,None),(5,1,1,[2]),(5,1,1,1)]
    assert all(not valid(*v) for v in bad)
    assert valid(Index(5),Index(-1),Index(1),map(Index,[4,0]))
    assert valid(3,1,0,iter([]))
    checks=0
    for n in range(3,16,2):
        for s in range(1,n):
            if gcd(n,s)>1:continue
            for d in range(n//2+1):
                for C in combinations(range(n),2*d):
                    assert direct(n,s,set(C))==valid(n,s,d,iter(C))
                    checks+=1
    print("bad, additional good, exhaustive",len(bad),2,checks)

