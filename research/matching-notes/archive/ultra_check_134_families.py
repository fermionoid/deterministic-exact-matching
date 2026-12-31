"""Independent checks on actual circular orders. C and Y are complements of kept sets."""
from collections import Counter
from math import gcd
from ultra_check_134_scan import gg

def valid(n,s,C):
    assert len(C)<n and len(C)%2==0 and all(0<=x<n for x in C)
    for step in (1,s):
        pos=[i for i in range(n) if (i*step)%n not in C]
        if any((b-a)%2==0 for a,b in zip(pos,pos[1:]+[pos[0]+n])):
            return False
    return True

def linear(u):
    d=5*u
    n=5*(d-2)
    assert gg(n,4)==d-2
    C=set()
    x=0
    for i in range(d):
        C.update((x,x+4))
        x+=3 if (i+1)%u==0 else 5
    C={x%n for x in C}
    assert x==n and len(C)==2*d and valid(n,4,C)
    assert Counter(i%5 for i in C)=={a:2*u for a in range(5)}
    for a in range(5):
        Y={i for i in range(n) if (i-a)%5<2}
        assert valid(n,4,Y) and len(Y)==2*d-4 and len(Y-C)==6*u-4

def square(s):
    h=s+1
    q=s-1
    n=h*q
    assert gg(n,s)==q
    odd={x for x in range(n) if x%q<2}
    assert valid(n,s,odd) and len(odd)==2*h
    for a in range(h):
        Y={x for x in range(n) if (x-a)%h<2}
        assert valid(n,s,Y) and len(Y-odd)==2*s-6
    if s<6:return
    C={x for x in range(n) if x%h in (0,1,s//2,s//2+1)}
    assert len(C)==4*q and valid(n,s,C)
    Y=set()
    for r in (1,4):
        for j in range(0,s-2,2):
            x=r+h*j
            Y.update((x,x+1,x+s,x+s+1))
    assert len(Y)==4*q-4 and valid(n,s,Y)
    if s in (6,8):
        for radius in range(s//2-1):
            count=near(n,s,C,radius)
            if radius<s//2-2:assert not count
            print("even s,D,changes,targets",s,n,radius,count)

def near(n,s,C,r):
    # Recursively place all A dimers with exactly r new labels. No row/cut argument.
    extra=[int(x not in C) for x in range(n)]
    target=len(C)//2-2
    def visit(start,stop,left,budget,y):
        if not left:
            return int(not budget and valid(n,s,y))
        count=0
        for a in range(start,stop-2*left+1):
            b=budget-extra[a]-extra[a+1]
            if 0<=b<=2*(left-1):
                count+=visit(a+2,stop,left-1,b,y|{a,a+1})
        return count
    count=visit(0,n,target,r,set())
    if extra[0]+extra[-1]<=r:
        count+=visit(1,n-1,target-1,r-extra[0]-extra[-1],{0,n-1})
    return count

if __name__=="__main__":
    for u in range(1,102,2):
        linear(u)
    for s in range(4,42,2):
        square(s)
    exceptions=Counter()
    for n in range(3,502,2):
        for s in range(1,n//2+1):
            if gcd(s,n)>1:continue
            a=pow(s,-1,n)
            if s>min(a,n-a):continue
            g=gg(n,s)
            if 3*g>n+2:
                exceptions[s]+=1
                assert n%6==5 and 3*g==n+4
    print("g violates bound, by reduced s:",dict(exceptions))
    print("all checks passed")

