"""Independent tests of block geometry, offset arithmetic, and the moment identities."""
from collections import Counter
from itertools import product
from ring_moment_trap import construct,parameters,split,arcs,check

def local(L,edges,lef,rig):
    # A literal physical path matcher. Compress forced runs to the next
    # available chord start/end. No classification of possible matchings.
    n=2*L
    chord={2*i:2*j+1 for i,j in edges.values()}
    costs=Counter()
    def visit(first,ends,cost):
        while first<n-rig:
            if first in ends:
                ends=ends-{first}
                first+=1
                continue
            z=chord.get(first)
            if z is not None:
                visit(first+1,ends|{z},cost+1)
            # at least one adjacent pair is now forced, or no continuation
            stop=min((*ends,n-rig,*(x for x in chord if x>first)))
            d=(stop-first)//2
            if d:
                cost+=(first%2)*d
                first+=2*d
            elif stop==n-rig or stop in ends:
                return
            else:
                cost+=first%2
                first+=2
        if first==n-rig and not ends:costs[2*cost+lef+rig]+=1
    visit(lef,set(),0)
    return costs

def family(p,c,s):
    T,h,b,M,A,K,a,L=parameters(p,c,s)
    D,r,C=construct(p,c,s)
    assert h==3*p+8+c+3*s and T==p+s+2 and b==h+1 and M+1==1<<b
    assert L==2*a==2*K*(M-1) and K==4*b+4 and D==h*L==2*r
    assert A==tuple(sorted([2**i-j*M for i in range(b) for j in (0,1)]))
    assert all(z and sum(split(z,b))==z and all(t in A for t in split(z,b)) for z in A)
    assert len(C)==len(set(C))==2*b*h
    side=lambda x:((x//2)^x)%2
    got=Counter();inc=set()
    for u,v,flag in C:
        assert u%2==0 and v%2==1 and side(u)==side(v)
        assert 0<u<v<2*D-1 and u//(2*L)==v//(2*L)
        for x in (u,v):
            y=x+1 if x%2 else x-1
            assert x not in inc and y not in inc
            inc.add(x)
        cost=(v-u+1)//2
        assert flag==(cost==a)
        got[u//(2*L),cost]+=1
    assert got==Counter((j,a+K*z) for j in range(h) for z in tuple(A)+(0,) if a+K*z)
    # Directly minimize the counts over all numbers of missing and marked blocks.
    for x in range(T+1,T+c+1):
        assert x+2<h
        for gone in range(3+s):
            for u in range(x-gone,x+1):
                assert u>=p+1
                assert h-gone-u-(h-1-u)//2>=p+1
    assert check(p,c,s)==(2*D,len(C))

def boundary(p,c,s):
    # A genuine boundary state with x=T+c, fixed first s blocks,
    # and both exposed points in the last block. All complete blocks
    # use offset zero or +1. The last open interval supplies the balance.
    T,h,b,M,A,K,a,L=parameters(p,c,s)
    x=T+c
    source=(0,)*x+(1,)*(h-1-x)
    run=a-K*(h-1-x)-2
    assert run%2==0 and 0<=run<L
    r=a*h
    def test(Y):
        assert Y[:s]==source[:s] and sum(a+K*z for z in Y)+run==r-2
        assert all(z==0 or z in A for z in Y)
        if Y.count(0)<=T:return 1
        i=[j for j,z in enumerate(Y) if j>=s and not z][:p+1]
        k=[j for j,z in enumerate(Y) if j>=s and z][:p+1]
        assert len(i)==len(k)==p+1
        nodes=[];size=0
        for J in product((0,1),repeat=p+1):
            y=list(Y)
            for b0,u,v in zip(J,i,k):
                if b0:y[u],y[v]=split(Y[v],b)
            y=tuple(y)
            nodes.append(((-1)**sum(J),y))
            if any(J):
                assert y.count(0)<Y.count(0)
                size+=test(y)
        # For each block, the finite set of local choices gives a
        # partition finer than the physical-edge 0/1 observations.
        # Check every joint marginal of <=p such observations.
        patterns={tuple([1]*len(nodes))}
        for j in i+k:
            for value in {y[j] for _,y in nodes}:
                patterns.add(tuple(int(y[j]==value) for _,y in nodes))
        for z in product(patterns,repeat=p):
            assert sum(w for j,(w,y) in enumerate(nodes) if all(t[j] for t in z))==0
        return size
    return test(source)
if __name__=="__main__":
    for b in (4,5,6,7,8,10,12,16,24,50):
        L,E=arcs(b,4*b+4)
        expected=Counter([0]+[2*(j-i+1) for i,j in E.values()])
        assert local(L,E,0,0)==expected
        assert local(L,E,1,1)==Counter([2*L])
        assert not local(L,E,1,0) and not local(L,E,0,1)
    print("single-block physical checks OK")
    for p,c,s in product((0,1,2,3,4,8,20,50,124),(1,2,5,12),(0,1,2,7)):
        family(p,c,s)
    print("144 parameter tests OK")
    print("boundary leaves",sum(boundary(p,c,s) for p,c,s in product(range(4),(1,2,3),(0,1,2))))

