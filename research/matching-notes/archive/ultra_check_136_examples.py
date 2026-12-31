"""Signed disk certificates. A labels are 1,...,m."""
from itertools import product
from ultra_check_136_disk import spec

def folded(m,s):
    return tuple((s*i+m)%(2*m+1)-m for i in range(1,m+1))
def disk(w):
    n=len(w);N=2*n+1
    assert sorted(map(abs,w))==list(range(1,n+1))
    chords=[tuple(sorted(((-a)%N,b%N))) for a,b in zip((0,)+w,w)]
    for i,(a,b) in enumerate(chords):
        for x,y in chords[:i]:
            if a<x<b<y or x<a<y<b:return False
    return True
def cuts(w):
    for i,(x,y) in enumerate(zip(w,w[1:])):
        if abs(x+y)==1 and x*y<0:
            lo=min(abs(x),abs(y))
            yield i,tuple(v if abs(v)<lo else v-2*(1 if v>0 else -1)
                          for v in w[:i]+w[i+2:])
def sizes(w):
    return spec(tuple(map(abs,w)))
def predicted(t,j):
    n=3*t-2*j
    return (tuple(range(1,j+1))+tuple(range(j+3,n+1,3))
            +tuple(range(-(n-2),-j,3))+tuple(range(j+2,n,3)))
def seek(w,end):
    if w==end:return [w]
    if len(w)<=len(end):return []
    for i,c in cuts(w):
        ans=seek(c,end)
        if ans:return [w]+ans
    return []
if __name__=='__main__':
    for t in range(3,41):
        w=folded(3*t,3)
        for j in range(t+1):
            assert w==predicted(t,j) and disk(w)
            U=list(cuts(w))
            assert len(U)==int(j<t)
            if len(w)<=15:assert sizes(w)[0]==(3 if j<t else 1)
            if t==3:print("t=3",w,sizes(w))
            if U:w=U[0][1]
    v=(4,-7,8,-3,1,5,-6,-2)
    seq=seek(folded(14,8),v)
    assert seq
    for w in seq:
        assert disk(w)
        print("reachable",w,sizes(w),[(i,sizes(x)) for i,x in cuts(w)])
    w=(-4,3,-2,-6,5,1)
    assert disk(w)
    print("loss",w,sizes(w),[(i,sizes(x)) for i,x in cuts(w)])
    b=(2,4,1,3,5)
    assert sizes(b)==(1,5)
    assert not any(disk(tuple(x*y for x,y in zip(b,sign))) for sign in product((1,-1),repeat=5))
    print("non-spherical",b,sizes(b))

