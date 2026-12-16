"""A zero pencil despite distinct edge labels. See order-trap.md.

One-based geometric labels in the derivation. Public numerical edge lists
are zero-based. The large example uses an implicit dense free rectangle.
"""
from collections import Counter
from itertools import product
from random import Random

from response import codes, interpolate


def packet():
    """A fully materialized example on 143 vertices per shore."""
    n=143
    a=9
    offsets=(0,10,20,30)
    flag_a=(0,0,1,1)
    flag_b=(0,1,1,0)
    special={}
    core={}
    signs={}
    for h,g in product(range(a), repeat=2):
        row=1+h+a*g
        x=n+1+h
        y=n+1+40+a*g
        for j,offset in enumerate(offsets):
            u=2*(2*h+flag_a[j])
            v=1+80*(2*g+flag_b[j])
            i,jj=u+2*v,2*u+v
            assert i not in core and jj not in core and i!=jj
            core[i]=(row,x+offset)
            core[jj]=(row,y+offset)
            for col,num,start,sgn in [(x+offset,u,x,1),(y+offset,v,y,-1)]:
                pot=(start*start-327*start, -num,-3*num*num)
                pair=(sgn*(-1)**j,pot)
                if col in special:
                    assert special[col]==pair
                special[col]=pair
            signs.setdefault(row,[]).extend([i,jj])
    free=sorted(set(range(n+1,2*n+1))-special.keys())
    assert len(free)==71 and len(core)==648
    ids=iter((i,j,int(i<=81 and p<35))
             for i in range(1,n+1) for p,j in enumerate(free))
    count=len(core)+n*len(free)
    assert max(core)<count
    es=[]
    for i in range(count):
        u,v,c=(*core[i],0) if i in core else next(ids)
        es.append((u-1,v-1,c))
    assert len(set((u,v) for u,v,c in es))==len(es)
    return n,es,special,signs,free


def packet_witness(n,es,special,free,r):
    """Find the rectangular matching directly, then assign the free columns."""
    neighbors={v:[] for v in special}
    loc={}
    for i,(a,b,_) in enumerate(es):
        loc[a+1,b+1]=i
        if b+1 in special:
            neighbors[b+1].append(a+1)
    assert all(len(x)==9 for x in neighbors.values())
    chosen={}
    def path(c,seen):
        for a in neighbors[c]:
            if a in seen:
                continue
            seen.add(a)
            if a not in chosen or path(chosen[a],seen):
                chosen[a]=c
                return True
        return False
    for c in neighbors:
        assert path(c,set())
    unused=sorted(set(range(1,82))-chosen.keys())
    assert len(unused)==9 and 0<=r<=9
    for a,c in zip(unused,free[:r]+free[35:35+9-r]):
        chosen[a]=c
    for a,c in zip(range(82,n+1),sorted(set(free)-set(chosen.values()))):
        chosen[a]=c
    pm=sorted(loc[a,c] for a,c in chosen.items())
    assert sorted(v for e in pm for v in es[e][:2])==list(range(2*n))
    assert sum(es[e][2] for e in pm)==r
    return pm


def check_packet():
    n,es,special,rows,free=packet()
    for indices in rows.values():
        base=Counter()
        weighted=Counter()
        for i in indices:
            u,v,_=es[i]
            sign,(a,b,c)=special[v+1]
            base[a,b,c]+=sign
            weighted[(u+1)*(v+1)-a,i-b,i*i-c]+=sign
        assert not any(base.values()) and not any(weighted.values())
    # Verify the actual label generator separately from the vector identity.
    for degree in (0,1,2):
        exps=codes(es,degree)
        m=len(es)
        base=1+degree*m**degree
        big=1+2*n*sum((m-1)**j*base**(j-1) for j in range(1,degree+1))
        for indices in rows.values():
            sum_by_exponent=Counter()
            for i in indices:
                v=es[i][1]+1
                sign,(a,b,c)=special[v]
                weight=a*big+(b if degree else 0)+(base*c if degree==2 else 0)
                sum_by_exponent[exps[i]-weight]+=sign
            assert not any(sum_by_exponent.values())
    for r in range(10):
        packet_witness(n,es,special,free,r)
    return dict(n=2*n,edges=len(es),core_rows=len(rows),special=len(special),
                feasible=list(range(10)),missed_degrees=[0,1,2])


def _det(mat,p):
    n=len(mat)
    det=1
    for j in range(n):
        k=next((i for i in range(j,n) if mat[i][j]),None)
        if k is None:
            return 0
        if k!=j:
            mat[k],mat[j]=mat[j],mat[k]
            det=-det
        row=mat[j]
        inv=pow(row[j],-1,p)
        det=det*row[j]%p
        for i in range(j+1,n):
            if mat[i][j]:
                a=mat[i]
                ratio=a[j]*inv%p
                for t in range(j+1,n):
                    a[t]=(a[t]-ratio*row[t])%p
    return det


def packet_probe(degree,shuffle=0):
    n,es,special,rows,free=packet()
    if shuffle:
        Random(shuffle).shuffle(es)
    # Nine active rows can use a free column, so the degree is at most nine.
    p=1000003
    values=[]
    w=[(1+pow(2,e,p))%p for e in codes(es,degree)]
    for y in range(10):
        a=[[0]*n for _ in range(n)]
        for (u,v,c),x in zip(es,w):
            a[u][v-n]=x*y%p if c else x
        values.append(_det(a,p))
    coeff=interpolate(values,p)
    if not shuffle and degree<=2:
        assert not any(coeff)
    return dict(degree=degree,shuffle=shuffle,nonzero=sum(bool(x) for x in coeff),
                residue_at_four=coeff[4])


Q=1<<18
GAMMA=37
ALPHA=18


def cube_face(j,short):
    """An active row and the four adjacent groups from its remaining bits."""
    shift=2*j
    mask=(1<<shift)-1
    B=(short & mask) | ((short & ~mask)<<2)
    return 1+j*Q+B,[B+(i<<shift) for i in range(4)]


def label(x,i):
    h=1<<i
    return GAMMA*x+(ALPHA*h if x&h==0 else -ALPHA*h)


def potential(x):
    vals=[x & (3<<(2*j)) for j in range(9)]
    g=sum(v*(1+j*Q) for j,v in enumerate(vals))+(x*x-sum(v*v for v in vals))//2
    c=sum(1<<(3*i) for i in range(18) if x>>i&1)
    return (g,x,GAMMA*x*x,GAMMA*GAMMA*x**3-ALPHA*(ALPHA+1)*c)


def check_cube():
    """Check every active entry exactly, omitting all zero-vector columns."""
    n=9*Q
    seen=bytearray(GAMMA*Q)
    used=bytearray(2*Q)
    active=bytearray(n)
    for j in range(9):
        for short in range(Q//4):
            row,xs=cube_face(j,short)
            assert 1<=row<=n and not active[row-1]
            active[row-1]=1
            base=Counter()
            weighted=Counter()
            matches=0
            for x in xs:
                digit_sum=sum((x>>(2*i))&3 for i in range(9))%4
                g,u,v,w=potential(x)
                for side in range(2):
                    edge=label(x,2*j+side)
                    assert 0<=edge<len(seen) and not seen[edge]
                    seen[edge]=1
                    col=n+1+Q*side+x
                    sign=(-1)**(x.bit_count()+side)
                    base[g,u,v,w]+=sign
                    weighted[row*col-g,edge-u,edge*edge-v,edge**3-w]+=sign
                    if digit_sum+4*side==j:
                        assert not used[Q*side+x]
                        used[Q*side+x]=1
                        matches+=1
            assert matches==int(j<8)
            assert not any(base.values()) and not any(weighted.values())
    assert all(used) and sum(active)==9*Q//4 and sum(seen)==18*Q
    # Complete the explicit witness without listing the free rectangle.
    inactive=n-sum(active)
    remaining=sum(active)-len(used)
    free=n-2*Q
    red=remaining//2
    assert free==inactive+remaining and red==Q//8 and remaining==Q//4
    # First red free columns, then first unmarked free columns, then the rest.
    assert red<free//2 and remaining-red<free-free//2
    return dict(vertices=2*n,active=sum(active),special=len(used),core=sum(seen),
                free=free,edges=sum(seen)+n*free,target=red)


def run(kind,x=0,y=0):
    if kind=='packet':
        return check_packet()
    if kind=='point':
        return packet_probe(x,y)
    if kind=='cube':
        return check_cube()
    raise ValueError(kind)


if __name__=='__main__':
    import sys,json
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
