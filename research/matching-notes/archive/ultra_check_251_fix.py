"""Test 250 fixes in both assertion modes. NetworkX is required."""
from robust_encoding import make, complete
from robust_integer import Instance
from itertools import combinations, islice


def check(ok):
    if not ok:
        raise RuntimeError('failed check')


def rejects(fn):
    try:
        fn()
    except (ValueError,TypeError):
        return
    raise RuntimeError('invalid input accepted')


class I:
    def __init__(self,v):self.v=v
    def __index__(self):return self.v


for tiny in (True,False):
    data=make(I(1),iter([(I(0),I(1),I(1))]),I(1),tiny=tiny)
    a=list(islice(complete(data,(0,)),190))
    b=list(islice(complete(data,iter([I(0)])),190))
    check(a==b and b[0]==((18,0),(18,1),1))
    if tiny:
        check(len(b)==190 and sum(w for _,_,w in b)==79)
        check(len(set(v for u,z,w in b for v in (u,z)))==380)
    for bad in ([-1],[1],[],[0,0],[0.0]):
        rejects(lambda:next(complete(data,iter(bad))))
data=make(1,iter([(0,1,0),(0,1,1)]),1,tiny=True)
rejects(lambda:next(complete(data,(0,))))
check(next(complete(data,iter([1])))==((18,0),(18,1),1))
rejects(lambda:make(1,[(0,0,1)],1))
rejects(lambda:Instance(-1,[]))
rejects(lambda:Instance(1,[(0,1,1.0)]))
n=24
E=[(i,j,int((i<n)==(j<n))) for i,j in combinations(range(2*n),2)]
g=Instance(I(n),(map(I,e) for e in E))
rejects(lambda:g.solve(13.0,1,2))
check(g.solve(I(13),I(1),I(2),I(1))[0]=='UNKNOWN')
check(g.solve(I(13),I(1),I(2),I(2))[0]=='NO')
print('fixes passed; __debug__',__debug__)

