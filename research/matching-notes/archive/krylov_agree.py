"""Common linear statistics of time-expanded injections, over exact rationals."""
from itertools import permutations
from collections import Counter,defaultdict
from krylov_frame import profile,packings,clear
from z3 import Solver,Real,Sum,sat,If, Int

def lift_masks(n,arcs,v,k):
    prev={i:i for i in range(n)}
    extra={i:(h,j) for h,(i,j) in enumerate(arcs)}
    # At the start of round t, inject if t != k and route every occupied
    # site to a distinct site. Record total uses of each extra arc.
    cur={0:{(0,)*len(arcs)}}
    for t in range(n):
        if t!=k:cur={m|1<<v:S for m,S in cur.items() if not(m>>v&1)}
        d=defaultdict(set)
        for m,F in cur.items():
            def rec(S,T,L):
                if not S:
                    d[T].update(tuple(x+y for x,y in zip(a,L)) for a in F)
                    return
                i=(S&-S).bit_length()-1
                j=(i+1)%n
                if not(T>>j&1):
                    rec(S^1<<i,T|1<<j,L)
                if i in extra:
                    h,j=extra[i]
                    if not(T>>j&1):
                        L[h]=1;rec(S^1<<i,T|1<<j,L);L[h]=0
            rec(m,0,[0]*len(arcs))
        cur=d
    return cur.get((1<<n)-1 if k==n else ((1<<n)-1)^(1<<v),set())

def vectors(p,k):
    n=len(p)
    arcs=[(i,(j+1)%n) for i,j in zip(p,p[1:])]
    for sign in (1,-1):
        for v in range(n):
            yield lift_masks(n,arcs if sign==1 else [((-j)%n,(-i)%n) for i,j in arcs],v,k)

def decide(p,k,verbose=False,limit=12000):
    n=len(p)
    s=Solver()
    x=[Real("x%d"%i) for i in range(n-1)]
    allv=[]
    for z,S in enumerate(vectors(p,k)):
        if not S:return False
        if len(S)>limit:return None
        L=sorted(S)
        q=[Real("t%d_%d"%(z,i)) for i in range(len(L))]
        s.add(Sum(q)==1,*[a>=0 for a in q])
        for i in range(n-1):
            s.add(x[i]==Sum([q[j]*r[i] for j,r in enumerate(L) if r[i]]))
        allv.append((L,q))
    assert not set.intersection(*(set(L) for L,q in allv)) or k in packings(profile(p))
    ok=s.check()==sat
    if verbose:
        print('solution?',ok,'counts',[len(L) for L,q in allv])
        if ok:
            m=s.model()
            print('x',[m[e] for e in x])
            for e,(L,q) in enumerate(allv):
                print(e,[(str(m[a]),t) for a,t in zip(q,L) if m[a].numerator_as_long()])
    return ok

if __name__=='__main__':
    decide((0,2,4,1,3),2,True)
    for n in range(3,9):
        st=Counter()
        for seq in permutations(range(1,n)):
            p=(0,)+seq
            W=profile(p)
            if any(i in row for i,row in enumerate(W)):continue
            for k in set(range(n+1))-packings(W):
                if k==1 or not clear(W,k):continue
                ok=decide(p,k);st[ok]+=1
                if ok:
                    print('fail',p,k,flush=True)
                    decide(p,k,True)
                    break
            if st[True]:break
        print(n,st,flush=True)
