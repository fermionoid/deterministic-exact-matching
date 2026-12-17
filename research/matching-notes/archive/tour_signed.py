"""Test signed polynomial in the two remaining colors on a chosen G count."""
from tour_winding import *
from random import Random
def test(p):
    k=len(p)
    by=defaultdict(Counter)
    def step(i,cols,b,a,sign):
        if i==k:
            by[b][a]+=sign
            return
        for j in (i,(i+1)%k,p[i]):
            if not (cols>>j)&1:
                step(i+1,cols|(1<<j),b+(j==p[i]),a+(i!=j and j!=p[i]),sign*(-1 if (cols>>j).bit_count()&1 else 1))
    step(0,0,0,0,1)
    return by
def random_perms(k,r):
    while True:
        tail=list(range(1,k))
        r.shuffle(tail)
        path=[0]+tail
        p=[0]*k
        for i in range(k):p[path[i]]=path[(i+1)%k]
        if single([(x-1)%k for x in p]):yield tuple(p)
def check(k,n=2000):
    psource=perms(k) if k<=9 else random_perms(k,Random(21234))
    counts=Counter()
    for j,p in enumerate(psource):
        if j>=n:break
        for b,t in test(p).items():
            stats=(bool(t[min(t)]),bool(t[max(t)]),bool(any(t.values())))
            if (not stats[2] or not (stats[0] or stats[1])) and not counts[stats]:print(k,p,b,t,flush=True)
            counts[stats]+=1
    print(k,counts,flush=True)
if __name__=='__main__':
    for k in range(3,22,2):
        check(k,100000 if k<11 else max(100,15000>>((k-11)//2)))
