from krylov_no import *
def expand(W,A,w):
    n=sum(w)
    offsets=[sum(w[:i]) for i in range(len(w)+1)]
    B=[(offsets[i+1]-1,offsets[j]) for i,j in A]
    U=[[(i+1)%n]+[j for s,j in B if s==i] for i in range(n)]
    return U,B

def run(seed,count,lo,hi,*modes):
    rng=random.Random(seed)
    st=Counter()
    if not modes:modes='partial pathfull small local random periodic pathplus circulant'.split()
    for t in range(count):
        m=rng.randint(lo,hi)
        mode=rng.choice(modes)
        A=sample(m,rng,mode)
        w=rng.choices([1,1,2,2,3],k=m)
        U,B=expand(None,A,w);n=len(U)
        S=sizes(U)
        gr=min(S-{0})
        for k in sorted(set(range(gr+1,n))-S,reverse=True):
            if not clear(U,k):continue
            st[mode]+=1
            if feasible(n,B,k):
                print('found',seed,t,mode,n,B,k,sorted(S),w,A,flush=True)
                feasible(n,B,k,True)
                return
        if t%100==99:print(t,st,flush=True)
    print('done',seed,count,st)

if __name__=='__main__':run(*map(int,sys.argv[1:5]),*sys.argv[5:])
