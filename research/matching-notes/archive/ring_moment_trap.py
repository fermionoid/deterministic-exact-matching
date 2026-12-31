"""Construct or check the family in ring_moment_trap.md without enumerating the large rings."""
from operator import index
from collections import Counter
from itertools import combinations


def parameters(p,c=2,s=0):
    p,c,s=map(index,(p,c,s))
    if p<0 or c<1 or s<0:raise ValueError
    T=p+2+s
    h=3*p+8+c+3*s
    b=h+1
    M=(1<<b)-1
    A=tuple(sorted(z for i in range(b) for z in (1<<i,(1<<i)-M)))
    K=4*b+4
    a=K*(M-1)
    L=2*a
    return T,h,b,M,A,K,a,L


def arcs(b,K):
    M=(1<<b)-1
    a=K*(M-1)
    L=2*a
    E=sorted(z for i in range(b) for z in (1<<i,(1<<i)-M) if z!=1-M)
    out={}
    for j,z in enumerate(sorted(E+[0]),1):
        w=a+K*z
        i=2*j
        out[z]=(i,i+w-1)
    return L,out


def construct(p,c=2,s=0):
    """Return compact ring parameters D, r and (left vertex,right vertex,marked)."""
    T,h,b,M,A,K,a,L=parameters(p,c,s)
    _,C=arcs(b,K)
    return h*L,h*a,[(2*(u*L+i),2*(u*L+j)+1,z==0) for u in range(h) for z,(i,j) in C.items()]


def split(z,b):
    M=(1<<b)-1
    x=z+M if z<0 else z
    y=x//2 if x>1 else (1<<(b-1))-(M if z<0 else 0)
    return y,z-y


def check(p,c,s):
    T,h,b,M,A,K,a,L=parameters(p,c,s)
    D,r,C=construct(p,c,s)
    assert D%4==0 and D==2*r and len(C)==2*b*h
    assert len({(u-1)//2 for edge in C for u in edge[:2]})==2*len(C)
    assert all(0<=u<v<2*D and (v-u)%4==3 for u,v,_ in C)
    assert sum(t for u,v,t in C)==h
    LL,S=arcs(b,K)
    assert LL==L and max(j for _,j in S.values())<L-1
    assert max(i for i,j in S.values())<min(j for i,j in S.values())
    assert all(a+K*z==j-i+1 for z,(i,j) in S.items())
    E=set(A)
    for z in A:
        u,v=split(z,b)
        assert u in E and v in E and u+v==z
    assert T+c+2<h
    for x in range(T+1,T+c+1):
        for removed in range(3+s):
            for u in range(x-removed,x+1):
                v=(h-u-1)//2
                if u>=0 and v>=0:
                    assert u>=p+1 and h-removed-u-v>=p+1
    return 2*D,len(C)


def small():
    # Reduced one-block graphs. Use smaller b and radius for literal PM enumeration.
    for b in (4,5,6):
        K=4*b+4
        L,C=arcs(b,K)
        n=2*L
        assert max(j for _,j in C.values())<L-1
        bits=sorted(C)
        for active in (0,1):
            cost=Counter()
            for d in range(len(bits)+1):
                for Q in combinations(bits,d):
                    nodes=[i for z in Q for i in (2*C[z][0],2*C[z][1]+1)]
                    if active:nodes.extend([0,n-1])
                    v=sorted([-1,n]+nodes)
                    if all((y-x)%2 for x,y in zip(v,v[1:])):
                        r=d+active+sum((y-x-1)//2 for x,y in zip(v,v[1:]) if (x+1)%2)
                        cost[r]+=1
            assert cost==(Counter([L]) if active else Counter([0]+[j-i+1 for i,j in C.values()]))
        print('block',b,L,len(bits),flush=True)


if __name__=="__main__":
    small()
    for p in range(21):
        for c in (1,2,3,4):
            for s in (0,1,2,5):
                n,m=check(p,c,s)
                if c==2 and s==0 and p in (0,1,2,3,5):
                    print('p',p,'vertices',n,'chords',m)
