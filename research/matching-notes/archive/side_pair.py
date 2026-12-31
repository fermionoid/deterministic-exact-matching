"""Enumerate port matchability in one side of a two-circle chord diagram."""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from check_partition import pairing
from cycle_span import bits,pc,pairs
from random import Random

@lru_cache(maxsize=None)
def pm(t):
    return tuple(tuple(F) for F in pairing(list(range(t))))
@lru_cache(maxsize=None)
def ids(t):
    return {e:sum(1<<i for i,F in enumerate(pm(t)) if e in F) for e in combinations(range(t),2)}
@lru_cache(maxsize=None)
def tests(t):
    k=t//2
    allset=(1<<len(pm(t)))-1
    buckets=[]
    groups={}
    def rec(j,mask):
        if j==t:
            if len(buckets)==2 or (len(buckets)==3 and all(len(B)<k for B in buckets)):
                groups[mask]=tuple(tuple(B) for B in buckets)
            return
        for B in buckets:
            if len(B)<k:
                z=mask
                for i in B:z&=~ids(t)[i,j]
                B.append(j);rec(j+1,z);B.pop()
        if len(buckets)<3:
            buckets.append([j]);rec(j+1,mask);buckets.pop()
    rec(0,allset)
    return sorted(groups.items(),key=lambda z:(len(z[1]),pc(z[0])))
def test(t,c):
    return next((w for u,w in tests(t) if u&c==u),None)
def alt(Q):
    if pc(Q)%2:return False
    z=0
    while Q:
        i=(Q&-Q).bit_length()-1
        if (i%2+1)==z:return False
        z=i%2+1
        Q&=Q-1
    return True

def realizable(n,M):
    U=[(1<<u)|(1<<v) for u,v in M]
    T=list(bits(((1<<n)-1)^sum(U)))
    r=len(T);k=r//2
    ends=[0]*(1<<len(U));ok={0}
    for j in range(1,len(ends)):
        ends[j]=ends[j&(j-1)]|U[(j&-j).bit_length()-1]
        if alt(ends[j]):
            B={h|j for h in ok if not j&h}
            ok|=B
    S={(i,j):[w for w,z in enumerate(ends) if alt(z|(1<<T[i])|(1<<T[j]))] for i,j in combinations(range(r),2)}
    W={(i,j):v for (i,j),v in S.items() if v}
    full=len(ends)-1
    @lru_cache(maxsize=None)
    def process(G,s):
        if not G:return s in ok
        return any(w&s==w and process(G[1:],s^w) for w in W.get(G[0],()))
    return sum(1<<i for i,F in enumerate(pm(r)) if process(F,full))
def check(n,t,E,c):
    w=test(t,c)
    if w is None:
        print('FAIL',n,t,E,pc(c),flush=True);return
    return tuple(sorted(map(len,w)))
if __name__=="__main__":
    rng=Random(28738)
    for t in [6,8,10]:
        for k in range(1,12):
            n=t+2*k
            ct=Counter()
            for _ in range(700 if t<10 else 80):
                M=pairs(n//2,rng)[:k]
                c=realizable(n,M); z=check(n,t,M,c)
                if z is None:quit()
                ct[z]+=1
            print(t,k,ct,flush=True)
