"""Ordered tests and greedy two-pair types for binary_fpt.md."""
from itertools import product

def par(x):
    return x.bit_count()&1

def matvec(rows,x):
    return sum(par(r&x)<<i for i,r in enumerate(rows))

def tr(rows):
    return [sum(((x>>i)&1)<<j for j,x in enumerate(rows)) for i in range(len(rows))]

def two_coords():
    seen = 0
    for a,b,p,t,si,sj in product(range(2),repeat=6):
        if not a^b^t:
            continue
        F=[2*a,b]
        W=[1+2*p,t+2]
        def closed(masks):
            u=s=0
            for v in masks:
                phase=(si+2*sj)^matvec(F,v)^matvec(W,u)
                s+=v.bit_count()-2*(v&phase).bit_count()
                u ^= v
            assert u==0
            return s
        x=closed([1,3,2])
        y=closed([3,2,1] if a else [2,1,3])
        assert {x,y}=={-2,2}
        seen+=1
    print('ordered signs',seen)

def types(n, groups, z, zp):
    # Collapse internal D to D+D^T. Skew off-diagonal and the diagonal
    # cancel in the ordered obstruction. A and B^T stay labeled.
    whole=(1<<n)-1
    masks=[0]
    for g in groups:
        masks += [x^g for x in masks]
    pairs=[(i,j) for i in range(n) for j in range(i)]
    Ds=[]
    for code in range(1<<len(pairs)):
        S=[0]*n
        for k,(i,j) in enumerate(pairs):
            if code>>k&1:
                S[i]|=1<<j
                S[j]|=1<<i
        Q=[row^whole^(1<<i) for i,row in enumerate(S)]
        if par(z & matvec(Q,zp)):
            Ds.append(S)
    count=0
    for A in product(masks,repeat=n):
        opts=[[r for r in masks if (r^A[i])>>i&1] for i in range(n)]
        for BT in product(*opts):
            for S in Ds:
                # Ordered discrepancy in the given coordinate direction.
                witnesses=[(i,j) for i in range(n) for j in range(n)
                           if i!=j and ((S[i]^A[i]^BT[i])>>j)&1]
                assert witnesses
                count+=1
    print('order',n,'tested',count,'expanded D types',count*(1<<len(pairs)))

def two_steps_not_enough():
    # D=A=0, B=J, all signs initially positive
    # z=(1,1,0), z'=(0,1,1) and Q=I+J
    assert par(3 & matvec([6,5,3],6))
    assert {v.bit_count()*(1+(-1)**par(v)) for v in range(8)}=={0,4}

if __name__=='__main__':
    two_coords()
    types(3,[7],3,6)
    types(4,[3,12],3,12)
    two_steps_not_enough()
