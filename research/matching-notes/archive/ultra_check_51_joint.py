"""Quotient the routing of a pair by suppressing private intermediate pairs."""
from ultra_check_51_price import *
from functools import lru_cache
import sys
@lru_cache(None)
def first(k):
    return {(P[3],P[4]):P for P in generate(0,k,True)}
@lru_cache(None)
def second(k):
    return {(P[3],P[4]):P for P in generate(1,k)}
stats=Counter()
@lru_cache(None)
def allowed(R,S,same,drop):
    k=len(R[0])
    x=first(k)[R];y=second(k)[S]
    if not all(test(0,1,x,y,t) for t in ((True,False) if drop else (same,))):return False
    stats[k,same,drop,0]+=1
    z=price(*graph((x,y),same,drop),drop=drop)
    if z:stats[k,same,drop,1]+=1
    return bool(z)
def ok(R,S,same,drop):
    p,q=R[3],S[3]
    H={t//2 for t in p}&{t//2 for t in q}
    d={}
    for x in p:
        if x//2 in H:
            v=len(d)+6
            d[x]=v;d[x^1]=v^1
    def reduced(W,l):return (tuple(d[x] for x in W if x in d),sum(x in d for x in W[:l]))
    return allowed(reduced(p,R[4]),reduced(q,S[4]),same,drop)
def audit(k,cases=None):
    U=list(generate(0,k,True))
    V=list(generate(1,k));W=list(generate(2,k))
    for same,delta in (cases if cases is not None else [(True,0),(False,0),(False,1)]):
        count=Counter()
        for R in U:
            left=[S for S in V if ok(R,S,same,delta)]
            right=[T for T in W if ok(T,R,True,delta*2)]
            for S in left:
                for T in right:
                    used=set(x//2 for Q in (R,S,T) for x in Q[3])
                    if len(used)!=k:continue
                    if k>=5 and any(sum(any(x//2==v for x in M[3]) for M in (R,S,T))<2 for v in used):continue
                    if not ok(S,T,same,0):continue
                    count['pair pass']+=1
                    data=graph((R,S,T),same,delta)
                    z=price(*data,drop=delta)
                    if z:
                        print('FOUND',k,same,delta,[Q[3:] for Q in (R,S,T)],data,z,flush=True)
                        return True
        print(k,same,delta,count,'pair stats',sorted(stats.items()),flush=True)
    return False
if __name__=='__main__':
    for k in range(int(sys.argv[1])+1 if len(sys.argv)>1 else 5):
        if audit(k):break
