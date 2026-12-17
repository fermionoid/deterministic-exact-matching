from winding_pack import *
from math import gcd
def quadrangles(n,s,k):
    import z3 as z
    x=[z.Bool('x%d'%i) for i in range(n)]
    t=z.Solver()
    t.add(z.PbEq([(u,1) for u in x],(n+k)//4),x[0])
    for i in range(n):
        a,b,c,d=[x[(i+j)%n] for j in (0,1,s,s+1)]
        t.add(z.Or(a,b,c,d),z.Or(z.Not(a),z.Not(b)),z.Or(z.Not(a),z.Not(c)))
    t.set(timeout=1500)
    out=t.check()
    if out!=z.sat:return str(out)
    return [i for i,u in enumerate(x) if t.model()[u]]
if __name__=="__main__":
    from collections import Counter
    c=Counter()
    for n in range(5,131,2):
        for s in range(1,n//2+1):
            if gcd(s,n)!=1 or min(pow(s,-1,n),n-pow(s,-1,n))<s:continue
            q,p,u,v=winding(n,s)
            for k in range((n-2)%4,q,4):
                if (k-1)*q<n:continue
                a=quadrangles(n,s,k)
                if isinstance(a,list):c['yes']+=1
                else:
                    c[a]+=1
                    if c[a]<=10:print(n,s,q,p,k,a,flush=True)
        if n%20==1:print(n,c,flush=True)
    print(c)
