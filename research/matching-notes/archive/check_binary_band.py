"""Exhaustive differential tests of the prescribed pairing search and dispatcher."""
from itertools import combinations,combinations_with_replacement
from random import Random
from collections import Counter
from binary_band import solve,solve_given
from binary_middle import xor,affine_rank,paired

cnt=Counter()
rng=Random(648828)
def test(x,k,targets):
    d=affine_rank(x)
    m=len(x)
    pairs,rest,_=paired(x,k) if d>=k else (None,None,None)
    vals={}
    for s in combinations(range(m),k):
        y=xor(x[i] for i in s)
        if pairs:
            h=k-sum((a in s)^(b in s) for a,b in pairs)
            t=sum(i in s for i in rest)
            vals[y]=min((h,t),vals.get(y,(k,k)))
        else:
            vals[y]=None
    for y in targets:
        if pairs:
            res=solve_given(x,k,y,pairs,rest,d,profile=True)
            assert (res is not None)==(y in vals)
            if res:
                assert res[1:]==vals[y]
                cnt['h'+str(res[1])]+=1
                cnt['t'+str(res[2])]+=1
        for w,z in [(k,y),(m-k,xor(x)^y)]:
            got=solve(x,w,z)
            assert (got is not None)==(y in vals),(x,w,z,got)
            if got is not None:
                assert len(set(got))==len(got)==w and xor(x[i] for i in got)==z
                cnt['yes']+=1
            else:
                cnt['no']+=1
    cnt['cases']+=1

x=[0, 1, 253, 255, 201, 205, 185, 177, 165, 181, 229, 197, 153, 217, 598, 726, 1535, 1279, 1409, 1150]
print('ten',solve_given(x,10,124,[(i,i+1) for i in range(0,20,2)],[],11,True))
assert solve_given(x,10,124,[(i,i+1) for i in range(0,20,2)],[],11,True)[1:]==(10,0)
for n in range(2,8):
    for x in combinations_with_replacement(range(8),n):
        for k in range(1,n//2+1):
            if affine_rank(x)>=k:
                test(x,k,range(8))
print('small',cnt,flush=True)
for d in range(3,12):
    for t in range(130):
        n=rng.randint(d+1,min(20,2*d+4))
        k=rng.randint(max(1,n//2-3),n//2)
        x=[rng.randrange(1<<d) for _ in range(n)]
        if n==2*k and t%2:
            x[-1]=xor(x[:-1])
        targets=[rng.randrange(1<<d) for _ in range(3)]
        targets+=[xor(x[i] for i in rng.sample(range(n),k))]
        test(x,k,targets)
print('all',cnt,flush=True)
