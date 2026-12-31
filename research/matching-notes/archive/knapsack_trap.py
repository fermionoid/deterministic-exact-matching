from itertools import combinations_with_replacement as multi
from random import Random
from collections import defaultdict

def support(s,d):
    # weights s grouped by multiplicity
    v=sorted(set(s))
    n=[s.count(t) for t in v]
    good=False
    states=defaultdict(list)
    for F in product(*[range(k+1) for k in n]):
        t=d-sum(i*a for i,a in zip(F,v))
        if t==0:good=True
        if not 0<t<v[-1]:continue
        for i,a in enumerate(v):
            if a<=t or F[i]==n[i]:continue
            N=set()
            for j,b in enumerate(v):
                if F[j]:
                    w=a-t
                    N.add((j,b-w) if b>w else (i,t+b) if b<w else None)
                if F[j]+(j==i)<n[j]:
                    N.add((j,t) if t<b else (i,t-b) if t>b else None)
            states[i,t].append((F,N))
    if not good:return {},0
    orig=len(states)
    while True:
        L=len(states)
        for k in list(states):
            states[k]=[(F,N) for F,N in states[k] if all(l in states for l in N)]
            if not states[k]:del states[k]
        if len(states)==L:break
    return { (v[i],t):values[0][0] for (i,t),values in states.items()},orig

from itertools import product
def scan():
    rng=Random(1)
    best=10**6
    for _ in range(30000):
        n=rng.randrange(4,11)
        s=sorted(rng.choices(range(2,15),k=n))
        if sum(s)>=best:continue
        d=sum(s[i] for i in range(n) if rng.randrange(2))
        d=min(d,sum(s)-d)
        if not d:continue
        x,a=support(s,d)
        if x:
            print(sum(s),s,d,len(x),a,x,flush=True)
            best=sum(s)

if __name__=='__main__':scan()

def buffet(s,d):
    R=defaultdict(list)
    v=sorted(set(s))
    n=[s.count(x) for x in v]
    for F in product(*[range(i+1) for i in n]):
        t=d-sum(a*b for a,b in zip(v,F))
        if t<0:continue
        N={t+w for f,w in zip(F,v) if f}
        N|={t-w for f,w,b in zip(F,v,n) if f<b and t>=w}
        R[t].append((F,N))
    if 0 not in R:return {}
    del R[0]
    while True:
        z=len(R)
        for t in list(R):
            R[t]=[(F,N) for F,N in R[t] if all(j in R for j in N)]
            if not R[t]:del R[t]
        if z==len(R):return {t:m[0][0] for t,m in R.items()}
