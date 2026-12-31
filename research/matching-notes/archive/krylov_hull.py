from krylov_no import *
def points(n,A):
    W=[[(i,(i+1)%n,-1)]+[(a,b,j) for j,(a,b) in enumerate(A) if a==i] for i in range(n)]
    S=defaultdict(set)
    def visit(i,mask,c,k):
        if i==n:
            S[k].add(tuple(b for b in c));return
        if not mask>>i&1:visit(i+1,mask|1<<i,c,k)
        for _,j,t in W[i]:
            if mask>>j&1:continue
            if t>=0:c[t]=1
            visit(i+1,mask|1<<j,c,k+1)
            if t>=0:c[t]=0
    visit(0,0,[0]*len(A),0)
    return S
def run(seed,count,lo,hi,*modes):
    rng=random.Random(seed)
    st=Counter()
    if not modes:modes='partial pathfull small local random periodic pathplus circulant'.split()
    for t in range(count):
        n=rng.randint(lo,hi)
        mode=rng.choice(modes);A=sample(n,rng,mode)
        X=points(n,A)
        for k in sorted(X):
            if k<=1 or k==n:continue
            P=X[k]
            for _ in range(3):
                c=[rng.randint(-100,100) for i in A]
                act=min(sum(x*y for x,y in zip(p,c)) for p in P)
                w,x=feasible(n,A,k,obj=c)
                st[mode]+=1
                if w<act-1e-6:
                    print('gap',seed,t,mode,n,A,k,act,w,c,x,sorted(P),flush=True);return
        if t%25==24:print(t,st,flush=True)
    print('done',st)
if __name__=='__main__':run(*map(int,sys.argv[1:5]),*sys.argv[5:])
