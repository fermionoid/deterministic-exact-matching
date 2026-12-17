"""Flow along a path with equal weights on the shortcuts."""
import itertools as it
from collections import Counter

def words(m, adjacent=False):
    def rec(a):
        if not a:
            yield []
        else:
            for j in a[1:]:
                if not adjacent and j==a[0]+1:continue
                for w in rec([i for i in a[1:] if i!=j]):
                    yield [(a[0],j)]+w
    yield from rec(list(range(2*m)))

def poly(w, denom=None):
    m=len(w)
    if denom is None:denom=[1]*m
    h=[sum(s for (a,b),s in zip(w,denom) if a<=j<b) for j in range(2*m-1)]
    out={}
    mp={a:(b,i) for i,(a,b) in enumerate(w)}
    def visit(lft,x,red,sign,prod):
        if not lft:
            out.setdefault(len(x),[]).append((x,tuple(sorted(h[i] for i in red)),sign*prod))
            return
        i=(lft & -lft).bit_length()-1
        if lft&(2<<i):visit(lft^(3<<i),x,red+[i],sign,prod)
        if i in mp:
            b,p=mp[i]
            if (lft>>b)&1:
                s=1 if (lft & ((1<<b)-1)).bit_count()%2 else -1
                visit(lft^(1<<i)^(1<<b),x+[p],red,s*sign,prod*denom[p])
    visit((1<<(2*m))-1,[],[],1,1)
    return out

def roots(val):
    return all(sum(s*product(t-h for h in v) for x,v,s in val)==0 for t in range(1+len(val[0][1])))

def product(it):
    x=1
    for i in it:x*=i
    return x

if __name__=='__main__':
  for bip in (False,True):
    for m in range(2,10):
      seen=0
      def gen():
        if not bip:yield from words(m)
        else:
            for p in it.permutations(range(m)):
                if all(v not in (u,u-1) for u,v in enumerate(p)):yield sorted(tuple(sorted((2*u,2*v+1))) for u,v in enumerate(p))
      for w in gen():
        if any(not any(a<=j<b for a,b in w) for j in range(2*m-1)):continue
        seen+=1
        for t,col in poly(w).items():
            if len(col)>1 and roots(col):
                print("bad",bip,m,w,t,col[:15])
                break
        else:continue
        break
      else:
        print("passed",bip,m,seen)
        continue
      break
