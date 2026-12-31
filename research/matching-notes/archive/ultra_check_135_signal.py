"""Integer translation-invariant trace/Pfaffian calculation and literal check."""
from math import gcd,comb

def gg(n,s):
    return min(max(b,x if x%2 else n-x) for b in range(1,n+1,2) for x in (b*s%n,))

def data(n,s):
    m=n//2
    def delta(a,h):
        return [x-y for x,y in zip(a[-h:]+a[:-h],a[h:]+a[:h])]
    C=[[1]+[0]*(n-1)]
    for j in range(m):
        C.append(delta(delta(C[-1],s),1))
    P=[1]
    for j in range(1,m+1):
        a=-n*sum(C[j-i][0]*P[i] for i in range(j))
        assert a%(2*j)==0
        P.append(a//(2*j))
    def exclusion(r):
        c=[v[r] for v in C]
        a=[v[(r-1)%n]-v[(r+1)%n] for v in C]
        b=[v[(r-s)%n]-v[(r+s)%n] for v in C]
        def conv(x,y):
            return [sum(x[i]*y[j-i] for i in range(j+1)) for j in range(m+1)]
        t=conv(a,b)
        z=conv(c,c)
        w=conv([v[0] for v in C],[v[0] for v in C])
        return conv(P,[w[i]-z[i]+(t[i-1] if i else 0) for i in range(m+1)])
    return P,exclusion

def details(n,s):
    P,ex=data(n,s)
    g=gg(n,s)
    zeros=[i for i,x in enumerate(P) if not x and (i%2==0 or i>=g)]
    if g in zeros:
        c=next(i for i in range(1,g,2) if (g+s*i)%n==0 or (g-s*i)%n==0)
        M=(g-c)//2
        assert g*g+c*c==2*n
        assert abs(ex(1)[g])==2*(comb(g-2,M-1)-(M if c==1 else 0))
    missing=set(zeros)
    for r in range(1,n//2+1):
        if not missing:break
        y=ex(r)
        missing={d for d in missing if y[d]==0}
    return g,zeros,sorted(missing)

if __name__=='__main__':
    import sys
    maxn=int(sys.argv[1]) if len(sys.argv)>1 else 201
    total=bad=zero=0
    for n in range(3,maxn+1,2):
        for s in range(1,n//2+1):
            if gcd(n,s)>1:continue
            a=pow(s,-1,n)
            if s>min(a,n-a):continue
            g,zeros,missing=details(n,s)
            if missing:print("missing",n,s,g,missing,flush=True)
            if zeros and n<30:print("zero",n,s,g,zeros,flush=True)
            total+=n//2+1;bad+=len(missing);zero+=len(zeros)
        if n%20==1 or n>=maxn-1:print("n,total,zero,bad",n,total,zero,bad,flush=True)

