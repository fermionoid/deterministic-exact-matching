"""Exhaust normalized small masks, both sides and independent affine DP truth."""
import binary_fpt as f
from ultra_check_74_oracles import need,val,X
from random import Random
from collections import Counter
from itertools import product
R=Random(7402)
count=Counter()

def direct(C,w,T,t,side=False,polar=False):
    n=len(C)
    feasible={s:s.bit_count()-2*((val(C,s)^w)&s).bit_count() for s in range(1<<n) if val(T,s)==t}
    def check(x):
        need((x is not None)==(0 in feasible.values()) and (x is None or feasible[x]==0),C,w,T,t,x,feasible)
    if side:
        for upper in (False,True):
            cand=[s for s,g in feasible.items() if not g or (g<0)==upper]
            x=f.side(C,w,T,t,upper)
            need((x is not None)==bool(cand) and (x is None or x in cand),'side',C,w,T,t,upper,x,cand)
            need(x is None or not any(y!=x and y&~x==0 for y in cand),'minimal')
            count['side']+=1
    if any(s.bit_count()%2 for s in feasible):
        try:
            f.masks(C,w,T,t)
        except ValueError:
            count['parity rejection']+=1
        else:
            raise RuntimeError('odd linear solution accepted')
        return
    check(f.masks(C,w,T,t))
    count['masks']+=1
    if polar and feasible:
        p,free,s0=f.lin(T,t)
        d=sum(x&(1<<i) for i,x in enumerate(C))
        clean=[x&~(1<<i) for i,x in enumerate(C)]
        check(f.low_polar(clean,w^d,T,t,s0,free))
        count['polar']+=1

def normalized(n):
    m=(1<<n)-1
    for x in range(1<<(n*n)):
        C=[(x>>(i*n))&m for i in range(n)]
        w=sum(v&(1<<i) for i,v in enumerate(C))
        yield [a & ~(1<<i) for i,a in enumerate(C)],w

def matrix_tests():
    direct([],0,[],0,True,True)
    direct([],0,[],1,True)
    for C,w in normalized(3):
        for row in range(8):
            for t in range(2):
                direct(C,w,[(row>>i)&1 for i in range(3)],t,True)
        for labels in ([1,1,1],[1,1,3],[1,3,1],[3,1,1],[1,3,5]):
            for t in {val(labels,s) for s in (0,3,5,6)}:
                direct(C,w,labels,t,polar=True)
    for C,w in normalized(4):
        direct(C,w,[3,3,1,1],2)
    for _ in range(1200):
        n=R.randrange(2,12)
        C=[R.getrandbits(n) for i in range(n)]
        w=R.getrandbits(n)
        q=R.randrange(1,n+2)
        T=[(R.getrandbits(q)<<1)|1 for i in C]
        s=R.getrandbits(n)
        t=val(T,s)&~1
        if R.getrandbits(1):
            # Deliberately redundant high labels, no contiguous T coordinates.
            T=[(x<<110)|x for x in T]
            t=(t<<110)|t
        direct(C,w,T,t,True,True)

def affine():
    for _ in range(2000):
        n=R.randrange(10)
        a=R.randrange(n+1)
        rows=[(R.getrandbits(2*n-a)<<a)|(1<<i) for i in range(a)]
        perms=list(range(2*n))
        R.shuffle(perms)
        rows=[sum(((v>>j)&1)<<i for i,j in enumerate(perms)) for v in rows]
        offset=R.getrandbits(2*n)
        directions=f.systematic((v,1<<i) for i,v in enumerate(rows))
        need(all(val(rows,s)==v for v,s in directions),'preimage')
        out=f.exact_affine(n,directions,offset)
        opts=[i for i in range(1<<a) if (offset^val(rows,i)).bit_count()==n]
        need(out in opts if opts else out is None,'affine',rows,offset,out,opts)
        count['affine']+=1

if __name__=='__main__':
    matrix_tests()
    affine()
    print('debug',__debug__,dict(count))
