"""B lower bound and obstruction to replacing small equal-charge pieces."""
from math import comb
from itertools import combinations
from ultra_check_82_families import Graph


def cycle(G,k,r):
    v=[G.point() for _ in range(2*k)]
    red=set()
    for i,u in enumerate(v):
        c=int(i%2==0 and i//2<r)
        if c:red.add(len(G.e))
        G.e.append((u,v[(i+1)%(2*k)],c))
    return v,red


def cubic(m):
    G=Graph()
    prev=None
    for j in range(m+1):
        v,red=cycle(G,4 if j<m else 3,1 if j<m else 3)
        if prev is not None:G.e.append((prev,v[0],0))
        prev=v[1]
    return G,red


def blocked(m):
    G=Graph()
    vertices=[(G.point(),G.point()) for _ in range(2*m)]
    for v,w in vertices:
        G.e.append((v,w,0))
    core=set(range(2*m))
    local={}
    for i in range(m):
        for j in (i,(i+1)%m):
            a=i
            b=j+m
            c=int((i,j)!=(0,0))
            h=len(G.e)
            G.e.append((vertices[a][0],vertices[b][1],c))
            G.e.append((vertices[b][0],vertices[a][1],1-c))
            local[i,j]={a,b,h,h+1}
    _,gate=cycle(G,m,m)
    return G,core|gate,local


def stats(G,F,X):
    assert X in F
    d=min(len(M^N) for M,N in combinations(F,2))
    radius=max(len(M^X) for M in F)
    return d,radius,sum(0<len(M^X)<2*d for M in F)


def main():
    for m in (4,6,8,10):
        G,gate=cubic(m)
        assert G.check()==3 and G.n+len(G.e)==17*m+12
        F=G.exact(3)
        X,=[M for M in F if gate<=M]
        result=stats(G,F,X)
        assert len(F)==1+comb(m,3) and result==(16,30,comb(m,3))
        print("cubic m,n,|F|,d,max,neighbors",m,17*m+12,len(F),*result)
    for m in range(3,10):
        G,X,local=blocked(m)
        assert G.check()==3
        X=frozenset(X)
        F=G.exact(m)
        assert len(F)==3
        result=stats(G,F,X)
        assert result==(4*m,6*m,2)
        gate={i for i in range(6*m,8*m)}
        for direction in (0,1):
            D=set().union(*(local[i,(i+direction)%m] for i in range(m)))
            assert (X^D^gate) in F
        good=[]
        for mask in range(1<<m):
            toggles=[local[i,(i+((mask>>i)&1))%m] for i in range(m)]
            if len(set().union(*toggles))==4*m:
                good.append(mask)
        assert good==[0,(1<<m)-1]
        print("blocked m,|F|,d,max,neighbors,mixings",m,len(F),*result,len(good))


if __name__=="__main__":
    main()

