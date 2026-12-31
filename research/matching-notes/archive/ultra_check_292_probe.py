"""Independent checks for symplectic_probe. Field arithmetic uses Python ints."""
from itertools import product
from random import Random


def wedge(u,v):
    return u[0]*v[1]-u[1]*v[0]


def tail_test(p,b):
    vectors=list(product(range(p), repeat=2))
    zero=((0,0),)*b
    count=tested=0
    for u in product(vectors,repeat=b):
        if u==zero:
            continue
        mult={tuple((a*x%p,a*y%p) for x,y in u) for a in range(p)}
        for v in product(vectors,repeat=b):
            if v in mult:
                continue
            tested+=1
            if any(wedge(x,y)%p for x,y in zip(u,v)):
                continue
            if any((wedge(u[i],v[j])+wedge(u[j],v[i]))%p
                   for i in range(b) for j in range(i)):
                continue
            count+=1
            pivot=next(x for x in u if x!=(0,0))
            assert all(wedge(pivot,y)%p==0 for y in u+v)
    assert count==(p+1)*(p**b-1)*(p**b-p)
    print("tail p,b,independent,compatible",p,b,tested,count)


def rank(mat,p):
    rows=[r[:] for r in mat]
    m=len(rows)
    h=0
    for j in range(len(rows[0])):
        i=next((i for i in range(h,m) if rows[i][j]%p),None)
        if i is None:
            continue
        rows[h],rows[i]=rows[i],rows[h]
        inv=pow(rows[h][j],-1,p)
        for i in range(h+1,m):
            a=rows[i][j]*inv%p
            if a:
                rows[i]=[(x-a*y)%p for x,y in zip(rows[i],rows[h])]
        h+=1
    return h


def pf(mat,p):
    # Congruence elimination, in interleaved position order.
    a=[r[:] for r in mat]
    n=len(a)
    v=1
    for h in range(0,n,2):
        j=next((i for i in range(h+1,n) if a[h][i]%p),None)
        if j is None:
            return 0
        if j!=h+1:
            a[h+1],a[j]=a[j],a[h+1]
            for row in a:
                row[h+1],row[j]=row[j],row[h+1]
            v=-v
        b=a[h][h+1]
        v=v*b%p
        inv=pow(b,-1,p)
        for i in range(h+2,n):
            for j in range(i+1,n):
                a[i][j]=(a[i][j]+(a[h][j]*a[h+1][i]-a[h][i]*a[h+1][j])*inv)%p
                a[j][i]=-a[i][j]
    return v


def example(case,p,rng):
    m=28 if case==2 else 26
    def base():
        a=[[0]*(2*m) for _ in range(2*m)]
        for i in range(m):
            a[2*i][2*i+1]=1
            a[2*i+1][2*i]=-1
        return a
    def make(side):
        a=base()
        for k in range(m//2):
            t=k+side
            if case==1:
                block=[[0,0],[0,1-side]]
            elif case==2:
                block=[[1,t],[t,t*t]]
            else:
                block=[[1-2*side,0],[0,1-2*side]]
            for i,j in product(range(2),repeat=2):
                u,v=4*k+i,4*k+2+j
                a[u][v]=block[i][j]
                a[v][u]=-block[i][j]
        return a
    a,b=make(0),make(1)
    def compressed(l):
        return [[sum(l[i]*a[2*u+i][2*v+j]*l[j] for i in range(2) for j in range(2))
                 for v in range(m)] for u in range(m)]
    low=min(rank(compressed(l),p) for l in [(1,x) for x in range(p)]+[(0,1)])
    diff=rank([[x-y for x,y in zip(r,t)] for r,t in zip(a,b)],p)
    assert (low,diff)==[(0,26),(26,56),(26,52)][case-1]
    def add(x,z):
        data=[r[:] for r in x]
        for i,j in product(range(m),repeat=2):
            data[2*i][2*j+1]+=z[i][j]
            data[2*i+1][2*j]-=z[i][j]
        return data
    nr=0
    for h in range(12):
        z=[[0]*m for _ in range(m)]
        if h:
            for i in range(m):
                for j in range(i,m):
                    z[i][j]=z[j][i]=rng.randrange(p)
        l=pf(add(a,z),p)
        r=pf(add(b,z),p)
        assert l==r
        nr+=l!=0
    print("example,p,min compressed rank,raw difference rank,nonzero pf/12",
          case,p,low,diff,nr)


if __name__=="__main__":
    tail_test(3,3)
    tail_test(5,2)
    rng=Random(292)
    for case,p in [(1,3),(2,17),(3,7)]:
        example(case,p,rng)
