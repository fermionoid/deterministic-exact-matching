from pillow_layers import *
from itertools import combinations
def ok(n,s,C):
    if 0 in C or len(C)%2:return False
    for a in (1,s):
        b=0
        for i in range(1,n+1):
            if i*a%n in C:b^=1
            elif b:return False
    return True
def layers(N=165,verify=19):
    F=E=W=L=0
    for n in range(3,N+1,2):
        for s in range(1,n):
            if gcd(n,s)!=1:continue
            q,p,u,v=winding(n,s)
            assert 3*q<=n+4 and ((2*q+p<=n) or n==5)
            C=shortest(n,s)
            assert (C is not None)==(q<=n//2)
            if C is not None:
                W+=1
                assert len(C)==2*q and ok(n,s,C)
            B=step_pair(n,s)
            T=set()
            for j,(x,y) in enumerate(even_chain(B),1):
                T.update([x,y,n-x,n-y])
                assert len(T)==4*j and ok(n,s,T)
                E+=1
            assert len(T)==4*(n//4)
            if n<=verify:
                for d in range(n//2+1):
                    yes=any(ok(n,s,set(S)) for S in combinations(range(1,n),2*d))
                    assert yes==(d%2==0 or d>=q)
                    if d%2==0:assert ok(n,s,even(n,s,d))
                    L+=1
            F+=1
    print("step pairs",F,"even nonempty layers",E,"first odd",W,"layers exhaustive",L)
if __name__=='__main__':layers()
