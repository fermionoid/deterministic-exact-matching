"""Round 230. Exhaustive per-permutation and functional-graph certificates."""
from collections import Counter
from itertools import combinations
from ultra_check_230_shape import check,score


def layer(Q,h):
    m=len(Q)
    assert check(Q)
    def rec(x,image,e):
        i=len(x)
        if e>h or e+m-i<h:
            return
        if i==m:
            inv=sum(a>b for a,b in combinations(x,2))
            yield tuple(x),(-1)**inv
            return
        for j in (i,(i+1)%m,Q[i]):
            if j not in image:
                yield from rec(x+[j],image|{j},e+(i==j))
    return list(rec([],set(),0))


def functional(Q,sig):
    m=len(Q)
    inv={j:i for i,j in enumerate(sig)}
    opts=[[(inv[j],(j!=i)-(sig[i]!=i)) for j in (i,(i+1)%m,Q[i]) if sig[i]!=j] for i in range(m)]
    vals=Counter()
    for flags in range(1<<m):
        dest=[l[flags>>i&1] for i,l in enumerate(opts)]
        seen=[-1]*m
        totals=[0]*m
        ct={0:1}
        for i in range(m):
            if seen[i]!=-1:
                continue
            x=i
            d=0
            while seen[x]==-1:
                seen[x]=i
                totals[x]=d
                x,step=dest[x]
                d+=step
            if seen[x]==i:
                net=d-totals[x]
                if not net:
                    ct={}
                    break
                a=ct.copy()
                for j,c in ct.items():
                    a[j+net]=a.get(j+net,0)-c
                ct=a
        vals[ct.get(0,0)]+=1
    return vals


def verify(Q,h,expected):
    m=len(Q)
    L=layer(Q,h)
    sig=tuple(range(h))+tuple(range(h+1,m))+(h,)
    print("Q",Q,"d",m-h,"size",len(L))
    signs=Counter()
    for a,x in L:
        hist=Counter()
        for b,y in L:
            r=sum(i!=j for i,j in zip(a,b))
            hist[r]+=x*y*(-1)**r
        z=sum(c*2**(m-r) for r,c in hist.items())
        signs[(z>0)-(z<0)]+=1
        if z<=0:
            freq=functional(Q,a)
            assert sum(k*v for k,v in freq.items())==z
            print(" ",a,z,dict(sorted(hist.items())),dict(sorted(freq.items())))
        if a==sig:
            assert z==expected==score(Q,h)
    assert sig in dict(L)
    print(" ",dict(signs))


def family(m):
    Q=[3,5,0,1]+list(range(6,m))+[4,2]
    b=m-1
    assert m%2==1 and m>=9 and check(Q)
    R=[(x-1)%m for x in Q]
    sig=[0,1]+list(range(3,m))+[2]
    got={}
    signed=0
    for i,j in combinations(range(m),2):
        holes={i,j}
        dest={(x-1)%m for x in holes}
        W=set()
        for y in dest:
            while y not in holes and y not in W:
                W.add(y)
                y=R[y]
        t=[x if x in holes else Q[x] if x in W else (x+1)%m for x in range(m)]
        if len(set(t))!=m:
            continue
        dist=sum(x!=y for x,y in zip(t,sig))
        # Use P^{-1} t to calculate the sign by its cycle count.
        visited=set()
        c=0
        for r in range(m):
            if r not in visited:
                c+=1
                while r not in visited:
                    visited.add(r)
                    r=(t[r]-1)%m
        sign=(-1)**(dist+m-c)
        got[i,j]=W,sign,dist
        signed+=sign*(1<<(m-dist))
    want={(0,1):({b},1,0), (0,4):({1,3,b},-1,3),
          (0,b):({3,b-1},-1,4), (1,2):({0},-1,3),
          (2,3):({1}|set(range(4,b)),-1,m), (2,4):({0,1,3},1,6),
          (3,4):({1,2,b},-1,5), (3,b):({2,b-1},-1,6)}
    for j in range(5,b):
        want[1,j]=({0,2,j-1,b},1,4)
    for j in range(6,b):
        want[4,j]=({0,1,2,3,j-1,b},-1,7)
    for i in range(5,b-1):
        want[i,b]=({0,2,3,i-1,b-1},-1,8)
        for j in range(i+2,b):
            want[i,j]=({i-1,j-1},-1,7)
    assert want==got
    assert signed==score(Q,2)==(233-(m-14)**2)*(1<<(m-8))-1
    if m in (29,31):
        print("family",m,signed)


if __name__=='__main__':
    verify([6,0,1,2,3,7,8,9,10,11,12,13,14,4,5],5,-12546)
    verify([5,4,1,0]+list(range(6,17))+[2,3],3,0)
    verify([2,0]+list(range(4,19))+[1,3],3,-235520)
    for m in range(9,80,2):
        family(m)
    print("family all odd sizes 9 to 79 checked")

