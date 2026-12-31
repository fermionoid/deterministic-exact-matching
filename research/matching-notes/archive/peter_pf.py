"""Default circulant Pfaffian integer values via cyclic traces."""
from collections import Counter
from math import gcd, comb
def oddgap(n,s):
    return min(max(b,abs((s*b%n if (s*b%n)%2 else s*b%n-n))) for b in range(1,n+1,2))
def traces(n,s):
    m=n//2
    p=[0]
    v=[1]+[0]*(n-1)
    for j in range(1,m+1):
        v=[v[(i+1+s)%n]+v[(i-1-s)%n]-v[(i+1-s)%n]-v[(i-1+s)%n] for i in range(n)]
        p.append(n*v[0]//2)
    return p
def conv(p):
    a=[1]
    for i in range(1,len(p)):
        v=-sum(a[i-j]*p[j] for j in range(1,i+1))
        assert v%i==0
        a.append(v//i)
    return a
def test(n,s):
    p=traces(n,s)
    return conv(p)
if __name__=="__main__":
 for n in range(3,152,2):
    for s in range(1,n//2+1):
        if gcd(n,s)>1 or min(pow(s,-1,n),n-pow(s,-1,n))<s:continue
        a=test(n,s);g=oddgap(n,s)
        missed=[d for d,u in enumerate(a) if u==0 and (d%2==0 or d>=g)]
        assert not any(u for d,u in enumerate(a) if d%2 and d<g)
        if missed and (s*s+1)%n:print('miss',n,s,g,missed,flush=True)
