from cycle_span import *

def obstr(M,P,explain=False):
    n=len(M);N=2*n;Q=(1<<N)-1-P
    if pc(P)!=n:return True
    mate=[0]*N
    for u,v in M:mate[u]=v;mate[v]=u
    for i in range(N):
        g=k=0
        for j in range(n):
            x=(i+j)%N
            g+=1 if (P>>x)&1 else -1
            k+=-1 if (mate[x]-i)%N<=j else 1
            if abs(g)>k:
                if explain:print(i,j,g,k)
                return True
    return False
def alt(H,P):
    u=H&-H
    while H:
        v=H&-H;H^=v
        if H and bool(P&v)==bool(P&(H&-H)):return False
    return True
def partition(M,P):
    A=[(1<<a)|(1<<b) for a,b in M]
    good=[]
    for S in range(1,1<<len(A)):
        if alt(sum(A[j] for j in bits(S)),P):good.append(S)
    ok={0:[]}
    for S in good:
        for T,L in list(ok.items()):
            if not S&T:ok[S|T]=L+[S]
    return ok.get((1<<len(A))-1),good
def test(seed=712):
    rng=Random(seed)
    for n in range(2,12):
        ct=Counter()
        for _ in range(40000):
            M=pairs(n,rng)
            P=sum(1<<j for j in rng.sample(range(2*n),n))
            if obstr(M,P):continue
            if alt((1<<(2*n))-1,P):continue
            x,g=partition(M,P)
            if x is None:
                print(n,M,bin(P),g,flush=True);return
            ct[len(x)]+=1
        print(n,ct,flush=True)
if __name__=='__main__':test()
