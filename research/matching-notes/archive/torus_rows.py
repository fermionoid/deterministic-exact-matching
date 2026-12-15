"""Common odd-gap witnesses sorted in thin bands."""
from pillow_layers import *
def mixed(n,s):
    q,p,u,v=winding(n,s)
    for r in range(q):
        h,rem=divmod(n-p*r,q)
        if not rem and (u*r-v*h)%n==0:break
    else:raise AssertionError
    # x*u = y*(-v) when x=q, y=p.  r*u+h*(-v)=0
    if r&1:return q,p,r,h,u,(-v)%n
    return p,q,h,r,(-v)%n,u
def inputs(n):
    for s in range(1,n//2+1):
        if gcd(n,s)>1 or min(pow(s,-1,n),n-pow(s,-1,n))<s:continue
        g,p,u,v=winding(n,s)
        for k in range((n-2)%4,g,4):
            if (k-1)*g>=n and 2*g<=n-k:yield n,s,k
def legal(n,s,S):
    for j in (1,pow(s,-1,n)):
        a=sorted(j*x%n for x in S)
        if not all((x-y)%2 for x,y in zip(a,a[1:]+[n+a[0]])):return False
    return True
def xy(n,q,p,r,h,i):
    return i*q+r*(i*p//h),i*p%h
def runs(n,s,k,z=1):
    q,p,r,h,u,v=mixed(n,s)
    data=[]
    # y depth k in stride z
    for i in range(h):
        b=i*p%h
        a=(z*b*v*pow(u,-1,n))%n
        data.append((a,b))
    data.sort()
    out=[]
    for i,(a,b) in enumerate(data):
        prev=data[i-1][0]-(n if i==0 else 0)
        lengthparity=(a-prev)%2
        out.append((b,lengthparity))
    return sorted(out)
def band(n,s,k,z=1):
    q,p,r,h,u,v=mixed(n,s)
    if (k-1)*z>=n:return
    # after multiplying, q,p may change, so derive period anew
    rows=[(z*b*v*pow(u,-1,n)%n,b) for b in range(h)]
    rows.sort()
    base=k//h
    C=[((k//h)-((k//h)%2))]*h
    for j in range(max(0,base-3),base+1):
        L=[j+int((a-rows[i-1][0]+(n if i==0 else 0)-j)%2) for i,(a,b) in enumerate(rows)]
        rem=k-sum(L)
        if rem<0 or rem%2:continue
        # extend a subset of lengths by two
        for low in (j,j+1):
            I=sorted((b,i) for i,(a,b) in enumerate(rows) if L[i]==low)
            if len(I)*2<rem:continue
            for run in [I[:rem//2],I[len(I)-rem//2:]]:
                E={i for b,i in run}
                S={z*v*(b+h*t)%n for i,(a,b) in enumerate(rows) for t in range(L[i]+2*(i in E))}
                if len(S)==k and legal(n,s,S):return S
if __name__=='__main__':
    from collections import Counter
    for M in [51,101,151,201,301]:
        C=Counter();bad=[]
        for n in range(7,M+1,2):
            for x in inputs(n):
                q,p,r,h,*_=mixed(*x[:2]);k=x[2]
                if band(*x):C[1]+=1
                elif band(*x,z=3):C[3]+=1
                else:C['bad']+=1;bad.append((x,(q,p,r,h)))
        print(M,C,bad[:5],flush=True)
