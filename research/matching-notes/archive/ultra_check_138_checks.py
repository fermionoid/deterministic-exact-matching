"""Independent tests of winding_pack and finite boundary cases."""
from math import gcd
import winding_pack as wp
from collections import Counter

def candidate(n,s):
    # Search the entire odd square independently of the manuscript method.
    return min((max(x,y),min(x,y)) for x in range(1,n,2) for y in range(1,n,2)
               if (x+s*y)%n==0 or (x-s*y)%n==0)
def legal(n,s,C):
    assert type(C)==set and C<=set(range(n))
    T=set(range(n))-C
    assert T
    for step in (1,pow(s,-1,n)):
        q=sorted(x*step%n for x in T)
        if any((y-x)%2==0 for x,y in zip(q,q[1:]+[q[0]+n])):return False
    return True
def cases(limit):
    cnt=Counter()
    special=Counter()
    for n in range(3,limit+1,2):
        for s in range(1,n):
            if gcd(n,s)>1:continue
            q,p,u,v=wp.winding(n,s)
            if n<=65:assert (q,p)==candidate(n,s)
            assert (q*u+p*v)%n==0
            B=None
            # Compare even to negative and oversize representatives on small inputs.
            for d in range(n//2+1):
                k=n-2*d
                try:C=wp.solve(n,s,d)
                except NotImplementedError:
                    assert d%2 and q<=d and k<q and (k-1)*q>=n
                    cnt["out"]+=1
                    continue
                if d%2 and d<q:
                    assert C is None
                    cnt["no"]+=1
                    continue
                if n<=31:
                    assert C==wp.solve(n,s-n,d)==wp.solve(n,s+10**50*n,d)
                assert len(C)==2*d and legal(n,s,C)
                if not d%2:cnt["even"]+=1;continue
                if (k-1)*q<n:cnt["progression"]+=1;continue
                assert k>=q and q>=3
                cnt["pack"]+=1
                if B is None:
                    B=[(r,(n-p*r)//q) for r in range(q) if (n-p*r)%q==0 and (r*u-((n-p*r)//q)*v)%n==0]
                    assert len(B)==1
                r,h=B[0]
                ell=(d//q - (1-(d//q)%2))
                rem=d-ell*q
                if k==q:special["k=q"]+=1
                if q==p:special["q=p"]+=1
                if ell>=3:special["ell>=3"]+=1
                if rem==2*q-2:special["R max"]+=1
                if rem==0:special["R=0"]+=1
                if p*r>n:special["pr>n"]+=1
                if gcd(q,p)>1:special["noncoprime q,p"]+=1
                if 0 in C:special["zero used"]+=1
                # Independent t calculation by nearest height rather than floor formula.
                def t(i):
                    a=(i*p)//q
                    return min((x for x in (a-1,a,a+1,a+2) if (x-i)%2==0),key=lambda y:abs(y*q-i*p))
                a=[(t(i+r)+h-t(i)-2*ell-1)//2 for i in range(q)]
                assert min(a)>=0 and sum(a)==rem+(k-q)//2
                if rem:
                    for sh in range(q):
                        U=[(sh+2*j)%q for j in range(q//2)]
                        if 2*sum(a[i] for i in U)>=rem:break
                    else:raise AssertionError
                    if sh:special["nonzero shift"]+=1
                    z=rem//2
                    for i in U:
                        if z and a[i] and i==q-1:special["seam square"]+=1
                        z-=min(z,a[i])
                    assert not z
    print("through",limit,dict(cnt),dict(special))

def boundary():
    out=[]
    for n in range(3,45,2):
        for s in range(1,n//2+1):
            if gcd(n,s)>1:continue
            inv=pow(s,-1,n)
            if s>min(inv,n-inv):continue
            g,p=candidate(n,s);d=(n-5)//2
            if d%2 and d>=g and 5<g and 4*g>=n and s!=2:out.append((n,s,g))
    print("remaining k=5 except step 2",out)
    assert out==[(23,7,7),(27,4,7),(43,15,11)]
    for r in range(2,101):
        q=4*r+1;n=(q*q+1)//2
        R={q*i for i in range(2*r+1)}|{q*2*r+i for i in range(1,2*r-1)}
        k=q-2;d=(n-k)//2
        assert d%2 and d>=q and (k-1)*q>=n and len(R)==k
        assert legal(n,q,set(range(n))-R)
    print('valid accepts out-of-range pair:',wp.valid(5,1,1,{5,6}))
    print('valid accepts duplicates:',wp.valid(5,1,2,[0,1,0,1]))
if __name__=='__main__':
    boundary()
    cases(125)

