"""Search for small connected examples all of whose edges are in full perfect matchings."""
from itertools import product, permutations
from random import Random
from collections import Counter

def candidates(n):
    return [(tuple(n*i+j for i,j in enumerate(p)),(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))) for p in permutations(range(n))]

def test(n,all_pm,x):
    E=[i for i,c in enumerate(x) if c>=0]
    PM=[(M,s,sum(x[i] for i in M)) for M,s in all_pm if all(x[i]>=0 for i in M)]
    if len(PM)<4:return
    if set().union(*(set(M) for M,s,r in PM))!=set(E):return
    V={0}
    for _ in range(n):
        for i in E:
            a,b=divmod(i,n)
            if a in V or b+n in V:V|={a,b+n}
    if len(V)!=2*n:return
    colors=sorted({r for M,s,r in PM})
    tests=[r for r in colors[1:-1] if not sum(s for _,s,t in PM if r==t)]
    if not tests:return
    fam=[]
    for A in [PM]+[[w for w in PM if (i in w[0])==bool(p)] for i in E for p in range(2)]:
        if not A:continue
        for fn in (min,max):
            opt=fn(w[2] for w in A)
            fam.append([M for M,s,r in A if r==opt])
    for rev in (False,True):
        sel=[A[-1 if rev else 0] for A in fam]
        b=Counter(i for M in sel for i in M)
        score=lambda M:sum(b[i] for i in M)
        while True:
            for j,(M,A) in enumerate(zip(sel,fam)):
                T=next((z for z in A if z!=M and score(z)>=score(M)),None)
                if T is not None:
                    sel[j]=T;b.subtract(M);b.update(T);break
            else:break
        for r in tests:
            c=Counter()
            for M,s,t in PM:
                if r==t:c[score(M)]+=s
            if not any(c.values()):
                return E,PM,r,list(b[i] for i in E),[A.index(M) for A,M in zip(fam,sel) if len(A)>1]

def seek():
    rng=Random(341)
    for n in (3,4,5):
        pm=candidates(n)
        rows=product((-1,0,1),repeat=n*n) if n==3 else (rng.choices((-1,0,1),weights=[4,3,3],k=n*n) for _ in range(40000))
        for z,x in enumerate(rows):
            ans=test(n,pm,x)
            if ans:
                print('hit',n,z,tuple(x),ans,flush=True)
                return
        print(n,'none',flush=True)

if __name__=='__main__':seek()

def audit_hit():
    x=(0,1,0,-1, -1,0,1,0, -1,0,1,1, 1,1,0,-1)
    E,PM,r,b,tied=test(4,candidates(4),x)
    assert not tied and r==2
    assert b==[25,18,7,7,18,25,18,7,25,25,7,18]
    mid=[M for M,s,t in PM if t==r]
    assert set(mid)=={(0,7,10,13),(2,5,11,12)}
    nonred=[M for M,s,t in PM if t in (0,4)]
    assert len(nonred)==2
    for M in mid:
        assert sum(b[E.index(i)] for i in M)==64
        assert sum(len(set(T)&set(M)) for T in nonred)==2
    rem=[(M,t) for M,s,t in PM if not {1,6}&set(M)]
    assert max(t for M,t in rem)==2 and [M for M,t in rem if t==2]==mid
    print('verified k=0,1 and obstruction for k=2')

if __name__=='__main__':audit_hit()
