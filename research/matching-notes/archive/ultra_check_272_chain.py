"""Independent numerical stress checks of interval junctions, not a graph oracle."""
from itertools import product
from math import gcd
from collections import Counter

def add(z,u,count):
    block=1
    while count:
        take=min(block,count)
        z|=z<<(take*u)
        count-=take
        block*=2
    return z

def span(A):
    ones=1
    low=high=0
    for w,t in A.items():
        if w<0:low+=w*t
        else:high+=w*t
        ones=add(ones,abs(w),t)
    return low,high,ones

def interval(spec,a,b):
    low,high,z=spec
    assert low<=a<=b<=high,(low,high,a,b)
    w=b-a+1
    assert ((z>>(a-low))&((1<<w)-1)).bit_count()==w

def package(A,p):
    S={0}
    M={}
    while len(S)<p:
        x=next(x for x in sorted(A,reverse=True) if any((t+x)%p not in S for t in S))
        M[x]=M.get(x,0)+1
        S |= {(x+t)%p for t in S}
    assert p not in M and sum(M.values())<=p-1
    M[p]=4*p+2
    return M

def tight(S):
    stats=Counter()
    for flags in product((-1,0,1),repeat=S):
        A=[s*i for i,s in enumerate(flags,1) if s]
        if not A or gcd(*A)!=1:continue
        p=max(map(abs,A))
        Q={x:(2*p+1 if abs(x)==p else p-1) for x in A}
        spec=span(Q)
        c=p*(p-1)
        interval(spec,spec[0]+c,spec[1]-c)
        stats['signed tight supports']+=1
    return stats

def test(s):
    C=2*s*s+2*s
    D=max(4000,10*C)
    m=4*D+4*C+4
    t=m-D
    assert t-2*C>D
    assert 4*s*s*m<=200*s*s*D
    stats=Counter()
    supports=[]
    for mask in range(1,1<<s):
        A=[i for i in range(1,s+1) if mask>>(i-1)&1]
        if gcd(*A)==1:supports.append(A)
    for A in supports:
        alpha=max(A)
        c=alpha*(alpha-1)
        # The full left-step table after deleting D cycles of each type.
        H=span({-x:t for x in A})
        interval(H,H[0]+c,-c)
        interval(H,-C,-C)
        assert H[0]+c+D<=-c
        for B in supports:
            if max(B)>alpha:continue
            beta=max(B)
            R=span({x:t for x in B})
            interval(R,c,C)
            assert beta*(beta-1)<=c
            M=package(A,alpha)
            assert sum(M.values())<=6*s
            m2=t-6*s*s
            # Simultaneously charge maximum collision loss to every second-table class.
            assert min(alpha*(4*alpha+2),m2)>=2*c
            U={-x:y for x,y in M.items()}
            U.update({x:m2 for x in B})
            interval(span(U),-c,c)
            stats['opposite junctions']+=1
            stats['unequal p']+=int(alpha!=beta)
            stats['no unit']+=int(1 not in A and 1 not in B)
    return stats

if __name__=='__main__':
    T=tight(9)
    for s in range(1,7):T.update(test(s))
    print(T)
    for D in range(4000,100000):
        L=D//4+1
        h=L//100
        assert L>=200 and h>=2*(D//1000) and h*500>=D and D//1000>=D/2000
    print("integer cut boundary checks passed")
