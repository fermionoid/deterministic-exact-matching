"""Characteristic coefficient map of interlaced subsets."""
from itertools import permutations
from collections import Counter
import random,sys
def perms(n, wide=False):
    for perm in permutations(range(n-1)):
        p=(n-1,)+perm
        j=0
        for i in range(n-1):
            j=p[j]
            if j==0:
                break
        if j or wide:
            if wide or all(x!=i and x!=i-1 for i,x in enumerate(p)):
                yield p

def subsets(p):
    n=len(p)
    d={}
    for s in range(1,1<<n):
        y=sorted(p[i] for i in range(n) if s>>i&1)
        l=[i for i in range(n) if s>>i&1]
        if any(not l[j]<=a or j+1<len(l) and l[j+1]<=a for j,a in enumerate(y)):continue
        odd=sum(p[x]>p[z] for x in l for z in l if x<z)
        d.setdefault(len(l),[]).append((s,1-(odd%2)*2))
    return d

def rk(rows, prime=1000000007):
    piv={}
    for a in rows:
        for i,x in enumerate(a):
            if x%prime==0:continue
            if i not in piv:
                v=pow(x,-1,prime)
                piv[i]=[j*v%prime for j in a]
                break
            a=[(y-x*z)%prime for y,z in zip(a,piv[i])]
    return len(piv)

def rank(d, vals):
    n=len(vals)
    p=1000000007
    f=[1]
    for a in vals:
        f.extend([a*t%p for t in f])
    return rk([[sum(sgn*f[s] for s,sgn in choices if s>>i&1)%p for i in range(n)] for choices in d.values()])

def leadrank(d,weights):
    n=len(weights)
    f=[0]
    for x in weights:f.extend([x+y for y in f])
    return rk([[(s>>i)&1 for i in range(n)]for s in [max(ch,key=lambda t:f[t[0]])[0] for ch in d.values()]])

def test(n):
    for p in perms(n):
        d=subsets(p)
        r=rank(d,[random.randrange(1,10**9) for i in p])
        a=max(leadrank(d,[2**i for i in p_]) for p_ in (p,range(n),range(n-1,-1,-1)))
        rr=rank(d,list(range(1,n+1)))
        b=len(d)
        yield (b-r,r-a,r-rr), p,d
if __name__=='__main__':
    random.seed(6)
    for n in range(3,int(sys.argv[1])+1):
        c=Counter()
        for m,p,d in test(n):
            c[m]+=1
            if m[0]>0 and c[m]==1:
                print("dep",p,m, {j:len(a) for j,a in sorted(d.items())})
        print(n,c,flush=True)
