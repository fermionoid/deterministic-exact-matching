"""Look for false zero and false positive solutions of truncated count equations."""
from hole_system import *
from hole_closure import Closure

def graph(n,style,rng):
    if style==0:
        # Matching with sparse forward arc choices.
        k=n//2
        A={(i,i+k,0) for i in range(k)}|{(i,(i+1)%k+k,1) for i in range(k)}
        dest=list(range(k))
        rng.shuffle(dest)
        A.update((i,d+k,rng.randrange(2)) for i,d in enumerate(dest) if d not in [i,(i+1)%k])
        return sorted(A)
    if style in (1,2,3):
        A=[(i,(i+1)%n,i%2) for i in range(n)]
        if style==3:A=[(i,(i+1)%n,rng.randrange(2)) for i in range(n)]
        T=list(range(n))
        rng.shuffle(T)
        A.extend((i,j,rng.randrange(2) if style!=2 else 1) for i,j in zip(T[::2],T[1::2]) if (i-j)%n not in (1,n-1))
        return A
    rows=[rng.randrange(2) for _ in range(n)]
    E=[(i,j,rows[i]^rows[j] if style==4 else rng.randrange(2))
        for i,j in combinations(range(n),2) if j-i in (1,n-1) or rng.random()<2.7/n]
    return E

def search(n,iters,seed):
    rng=Random(seed+912*n)
    count=Counter()
    for r in range(iters):
        E=graph(n,r%6,rng)
        g=Closure(n,E,2)
        S=g.undecided()
        g.truth.cache_clear()
        count["all"]+=1
        if not S:continue
        count["possible"]+=1
        h=Instance(n,E,depth=2,seconds=2,poly_bound=False)
        rng.shuffle(S)
        for t,label in S[:4]:
            try:y=h.test(t,label=='yes')
            except ValueError:y=None
            count[label,y]+=1
            if y:
                print("candidate",n,r,t,label,E,h.truth(0),flush=True)
                break
        h.truth.cache_clear()
        if r%20==19:print("step",n,r,count,flush=True)
    print("total",n,count,flush=True)
if __name__=="__main__":
    for n in [16,18,20,22,24]:
        search(n,82 if n<21 else 35,85120)
