"""Exercise both closed-walk constructions, homogeneous sets, and reference routines."""
import binary_fpt as f

def array(r,N,kind,flip=0):
    n=N*r
    c=[0]*n
    for i in range(n):
        for j in range(n):
            if i==j: continue
            edge=(kind!='R' and i//r>j//r)
            if i//r==j//r and r==4:
                a,b=i%4,j%4
                edge=(a==3 or b!=3 and (a+1)%3==b)
            if edge:
                c[j]|=1<<i
    return c

def cases(r,N,kind,anchor_flip):
    a=4 if r==4 else 2
    c=array(r,N,kind)
    n=N*r+a
    c=[0]*a+[v<<a for v in c]
    head=(1<<a)-1
    rest=((1<<n)-1)^head
    if r==4:
        prefix=array(4,1,'T')
        c[:a]=[v^rest for v in prefix]
    w=head if anchor_flip else 0
    T=[1|(1<<(i+1)) for i in range(a)]+[1]*(n-a)
    t=f.act(T,head)
    _,free,s0=f.lin(T,t)
    assert s0==head
    tour=(r==4)
    blocks,_=f.greedy_blocks(c,w,T,s0,tour)
    seq=f.homogeneous(c,w,T,s0,blocks)
    val=f.amplify(c,w,T,t,s0,free,seq,tour)
    assert val is not f.FALLBACK,(kind,len(seq))
    res=f.masks(c,w,T,t)
    if kind=='R' and not anchor_flip:
        assert val is None and res is None
    else:
        for u in [res,val]:
            assert u is not None and f.act(T,u)==t and f.score(c,w,u)==0
    print(kind,N,anchor_flip,'blocks',len(blocks),len(seq),'seed score',f.score(c,w,s0),'mask',val)

for r,kind in [(3,'R'),(3,'P'),(4,'T')]:
    for flip in [0,1]:
        cases(r,16,kind,flip)


# Round 72. Matrices with equal internal types but different effects on the anchor.
def anchor_regression(m):
    n=4+4*m
    masks=[0,15,3]+[0]*m
    c=[0]*n
    for i in range(n):
        for j in range(n):
            if i//4==j//4:
                a=((10,12,9,0)[i%4]>>(j%4))&1
            elif i<4:
                a=(masks[j//4-1]>>i)&1
            elif j<4:
                a=1^((masks[i//4-1]>>j)&1)
            else:
                a=int(i>j)
            c[j]|=a<<i
    T=[1|((1<<(i+1)) if i<3 else 0) for i in range(n)]
    blocks,parts=f.greedy_blocks(c,0,T,15,True)
    seq=f.homogeneous(c,0,T,15,blocks)
    assert len({tuple(c[i]&15 for i in p) for p in seq})<=1
    s=f.masks(c,0,T,14)
    assert s is not None and f.act(T,s)==14 and f.score(c,0,s)==0
    print('anchor regression',m,len(seq),s)

anchor_regression(4)
anchor_regression(25)

