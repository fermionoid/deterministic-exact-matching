"""Compare the actual optional solver with subset enumeration and true matchings."""
from itertools import combinations
from collections import Counter
from random import Random
from sys import getrecursionlimit
from fractions import Fraction
from slot_tree import solve
from ultra_check_45_cone import pms,indices,mask
from ultra_check_45_local import switches,tree,enumerate_trees

def evalformal(n,O,S):
    if not S:return None
    D=tuple((O[j][0],O[j][1]) for j in S)
    A=sorted(x for e in D for x in e)
    if len(A)!=len(set(A)) or any((a-b)%2==0 for a,b in zip(A,A[1:]+A[:1])):return None
    if not tree(D):return None
    if any(O[S[i]][4]&O[S[j]][4] for i,j in switches(D)):return None
    return sum(O[j][2] for j in S),sum(O[j][3] for j in S)%2

def oracle(n,O):
    out={}
    def rec(U,S):
        if not U:
            res=evalformal(n,O,S)
            if res:
                w,t=res
                if t not in out or w<out[t]:out[t]=w
            return
        a=next(indices(U))
        rec(U^(1<<a),S)
        for j,(x,y,*_) in enumerate(O):
            if a not in (x,y):continue
            b=x^y^a
            if U>>b&1:rec(U^(1<<a)^(1<<b),S+(j,))
    rec((1<<n)-1,())
    return out
def compare(n,O):
    R=solve(n,O)
    assert {t:w for t,(w,s) in R.items()}==oracle(n,O),(n,O,R)
    for t,(w,s) in R.items():assert evalformal(n,O,s)==(w,t)
def patterns():
    stats=Counter()
    for k in range(2,8):
        for D in enumerate_trees(k):
            exc=switches(D)
            O=[(x,y,-1,i%2,1<<i) for i,(x,y) in enumerate(D)]
            R=solve(2*k,O)
            assert min(w for w,s in R.values())==-k
            for t,(w,s) in R.items():assert evalformal(2*k,O,s)==(w,t)
            stats['admitted']+=1
            if exc:
                i,j=min(exc)
                x,y,w,t,_=O[j];O[j]=(x,y,w,t,1<<i)
                R=solve(2*k,O)
                assert all(w>-k for w,s in R.values())
                for t,(w,s) in R.items():assert evalformal(2*k,O,s)==(w,t)
                stats['blocked']+=1
    rng=Random(459)
    for n in range(2,13,2):
        for i in range(64):
            O=[]
            for _ in range(rng.randrange(0,3*n+1)):
                a,b=rng.sample(range(n),2)
                w=rng.randrange(-3,4)
                if i%13==0:w*=1<<413
                O.append((a,b,w,rng.randrange(2),rng.randrange(6)))
            compare(n,O);stats['random']+=1
    print('patterns',dict(stats),flush=True)

def application(d,h,E,w,L,P,stats,perturb):
    n=d+h;m=len(E)
    D=mask(range(d));F=mask(range(d,d+h//2))
    if perturb:w=[(x<<m)+(0 if (F|D)>>j&1 else (1<<j)) for j,x in enumerate(w)]
    def val(p):return sum(w[i] for i in indices(p))
    def tag(p):return (p&L).bit_count()%2
    true=min((val(p) for p in P if tag(p)),default=None)
    opts=[];pure=[]
    def keep(B,k,x):
        if k not in B or B[k]>x:B[k]=x
    def local(U):
        Q=[j for j,(a,b) in enumerate(E) if not (D>>j&1) and a in U and b in U]
        B=sorted(U);pos={x:i for i,x in enumerate(B)}
        for q in pms(len(B),[(pos[E[j][0]],pos[E[j][1]]) for j in Q]):
            yield mask(Q[i] for i in indices(q))
    # Divide the outside into the true connected components and keep the cheapest
    # representative for each endpoint pair, mask, and binary label.
    comps=[];T=set(range(d,n))
    while T:
        S={min(T)}
        for _ in range(h):
            for a,b in E:
                if min(a,b)>=d and (a in S or b in S):S.update((a,b))
        T-=S;comps.append(S)
        pure.extend(val(q) for q in local(S) if tag(q))
    for a,b in combinations(range(d),2):
        best={}
        for S in [set()]+comps:
            for q in local(S|{a,b}):
                if S and not any(max(E[j])>=d and min(E[j])<d for j in indices(q)):continue
                touched=mask(j for j in indices(F) if E[j][0] in S and not q>>j&1)
                keep(best,(tag(q),touched),val(q))
        opts.extend((a,b,v,t,r) for (t,r),v in best.items())
    R=solve(d,opts)
    if 1 in R:
        q,s=R[1];assert evalformal(d,opts,s)==(q,1)
        pure.append(q)
        used=0
        for j in s:
            if used&opts[j][4]:stats['winning_overlap']+=1;break
            used|=opts[j][4]
    ans=min(pure,default=None)
    assert ans==true,(E,w,L,opts,true,ans)
    stats['query']+=1
    if ans==None:stats['none']+=1
    elif perturb:
        low=ans% (1<<m)
        assert not low&(F|D)
        assert any((p&~(F|D))==low and tag(p) and val(p)==true for p in P)
        stats['decoded']+=1

def actual():
    rng=Random(4553);stats=Counter()
    for d in [4,6,8,10]:
        for h in [0,2,4,6]:
            for rep in range(18):
                E=[(i,(i+1)%d) for i in range(d)]+[(i,i+1) for i in range(d,d+h,2)]
                base=len(E)
                for a,b in combinations(range(d+h),2):
                    if rng.random()<(0.25 if a<d else 0.15):
                        E.append((a,b))
                        if rng.random()<0.11:E.append((a,b))
                P=pms(d+h,E)
                L=mask(j for j in range(base,len(E)) if rng.randrange(2))
                w=[0]*base+[rng.randrange(0,6) for _ in E[base:]]
                ids=list(range(base,len(E)));rng.shuffle(ids)
                for j in ids[:4]:
                    old=w[j];w[j]=-1
                    if any(sum(w[t] for t in indices(p))<0 for p in P):w[j]=old
                stats['negative']+=int(min(w)<0)
                stats['instances']+=1
                for perturb in [False,True]:application(d,h,E,w,L,P,stats,perturb)
    print('graphs',dict(stats),flush=True)

def limits():
    # 4-cycle, F=(4,5), and arms 04,14,25,35 with IDs 5..8.
    # Only edge 25 has original price and label one.
    B=[(0,2,1,1,16),(0,3,0,0,16),(1,2,1,1,16),(1,3,0,0,16)]
    R=solve(4,B)
    assert R[1][0]==1 and set(R[1][1])=={0,3}
    Z=[(a,b,(w<<9)+(1<<(5+a))+(1<<(5+b)),t,r) for a,b,w,t,r in B]
    A=solve(4,Z)
    assert A[1]==(704,(2,)) and A[1][0]%512==mask([6,7])
    print('optimal collision and recovered row',R[1],A[1])
    # Nonadjacent endpoints, only one additional chord. No parallel edges needed.
    n=2*getrecursionlimit()+6
    try:
        assert solve(n,[(0,n-3,1,1,0)])=={1:(1,(0,))}
        print('no recursion error on this interpreter',n)
    except RecursionError:
        print('recursion failure',n,getrecursionlimit())
    O=[(0,1,Fraction(1,8),1,0),(0,1,0,1,0)]
    W=[(a,b,(1<<6)*w+(1<<(4+i)),t,r) for i,(a,b,w,t,r) in enumerate(O)]
    assert solve(4,O)[1][1]==(1,) and solve(4,W)[1][1]==(0,)
    print('unscaled rationals',solve(4,O),solve(4,W))
if __name__=='__main__':
    limits()
    patterns()
    actual()
