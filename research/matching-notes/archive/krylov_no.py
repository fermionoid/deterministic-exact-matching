"""Search for false common statistics, biasing towards rare holes."""
from krylov_lp import *
from krylov_frame import lifted_match,reverse
from functools import lru_cache

def sizes(W):
    n=len(W)
    @lru_cache(None)
    def visit(i,mask):
        if i==n:return 1
        z=0 if mask>>i&1 else visit(i+1,mask|1<<i)
        for j in W[i]:
            if not(mask>>j&1):z|=visit(i+1,mask|1<<j)<<1
        return z
    bit=visit(0,0)
    visit.cache_clear()
    return {k for k in range(n+1) if bit>>k&1}

def sample(n,rng,mode):
    T=range(n)
    if mode in ('path','partial','pathplus','pathfull'):
        p=rng.sample(T,n)
        A=[(i,(j+1)%n) for i,j in zip(p,p[1:]) if (j+1)%n!=i or mode=='pathfull']
        if mode=='partial':A=rng.sample(A,rng.randint(2,len(A))) if len(A)>=2 else A
        if mode=='pathplus':
            A=[(i,(i+1-x)%n) for i,x in enumerate(rng.choices([2,3,4],k=n))]
            A.extend(rng.sample([(i,j) for i in T for j in T if j!=i and j!=(i+1)%n],rng.randint(0,3)))
    elif mode=='local':
        ds=rng.sample(range(2,n),rng.randint(1,min(4,n-2)))
        if rng.random()<.5:ds=[d if d%2==0 else d-1 for d in ds]
        A=[(i,(i+1-rng.choice(ds))%n) for i in T if rng.random()<.95]
        if rng.random()<.6:A.extend((rng.randrange(n),rng.randrange(n)) for _ in range(rng.randint(1,4)))
    elif mode=='circulant':
        ds=rng.sample(range(2,n),rng.randint(2,3))
        A=[(i,(i+1-d)%n) for i in T for d in ds if rng.random()<.8]
    elif mode=='small':
        A=[(i,(i+1-rng.randint(2,5))%n) for i in T if rng.random()<.9]
    elif mode=='periodic':
        rows=[rng.randrange(2,n) for _ in range(rng.randint(1,4))]
        A=[(i,(i+1-rows[i%len(rows)])%n) for i in T]
    else:
        A=rng.sample([(i,j) for i in T for j in T if i!=j and (i+1)%n!=j],rng.randint(2,n+3))
    return sorted(set((i,j) for i,j in A if j!=i and j!=(i+1)%n or j==i and mode=='pathfull'))

def run(seed,trials,lo,hi,*modes):
    rng=random.Random(seed)
    st=Counter()
    if not modes:modes='partial pathfull small local random periodic pathplus circulant'.split()
    for t in range(trials):
        n=rng.randint(lo,hi)
        mode=rng.choice(modes)
        A=sample(n,rng,mode)
        W=[[(i+1)%n]+[b for a,b in A if a==i] for i in range(n)]
        S=sizes(W)
        gr=min(S-{0})
        for k in sorted(set(range(gr+1,n))-S,reverse=True):
            if not clear(W,k):continue
            st[mode]+=1
            if feasible(n,A,k):
                print('found',seed,t,mode,n,A,k,S,flush=True)
                feasible(n,A,k,True)
                return
        if t%500==499:print(t,st,flush=True)
    print('done',seed,trials,st)

if __name__=='__main__':run(*map(int,sys.argv[1:5]),*sys.argv[5:])
