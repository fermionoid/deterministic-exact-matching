"""Search for decompositions where every nonlocal group has exactly two bridges."""
from ultra_check_39_overlay import *
def pair_table(A):
    n,H,P,R,O=A
    def possible(S,p=()):
        return alternating(tuple(sorted([x for j,e in enumerate(H) if S>>j&1 for x in e]+list(p))))
    @lru_cache(None)
    def pure(S):
        if not S:return True
        T=S
        while T:
            if T&S&-S and possible(T) and pure(S^T):return True
            T=(T-1)&S
        return False
    full=(1<<len(H))-1
    for S in range(1,full+1):pure(S)
    pairs=[[tuple(sorted((S for S in range(full+1) if i!=j and possible(S,(i,j))),key=int.bit_count)) for i in P] for j in P]
    return full,pairs,pure
def attempt(k,A,B,sigma):
    U,X,a=A
    V,Y,b=B
    bad=set()
    def go(S,D,E):
        if not S:return a(D) and b(E)
        if (S,D,E) in bad:return False
        i=(S&-S).bit_length()-1
        R=S^(1<<i)
        while R:
            j=(R&-R).bit_length()-1
            R^=1<<j
            for l in X[i][j]:
                if l&D!=l:continue
                for r in Y[sigma[i]][sigma[j]]:
                    if r&E==r and go(S^(1<<i)^(1<<j),D^l,E^r):return True
        bad.add((S,D,E))
        return False
    return go((1<<k)-1,U,V)
def search(k,nmax):
    G=defaultdict(list);reps=[]
    tables=[]
    num=0;fail=0
    for n in range(k,nmax+1,2):
        shapes=list(sides(n,k))
        print(k,'n',n,'sides',len(shapes),flush=True)
        for A in shapes:
            i=len(reps);reps.append(A);tables.append(pair_table(A))
            F=[]
            for Q in A[4]:
                f=normalize(A[3][0],Q,k)
                R=relabel(A[3][1],invert(f))
                O=frozenset(relabel(z,invert(f)) for z in A[4])
                F.append((i,f,R,O))
            for j,f,R,O in F:
                for s in (1,-1):
                    for r in range(1 if s==1 else 0,k,2):
                        g=compose(f,tuple((s*t+r)%k for t in range(k)))
                        h=invert(g)
                        T=relabel(A[3][1],h)
                        for P in A[4]:
                            G[relabel(P,h)].append((i,g,T))
            for j,f,R,O in F:
                for b,g,T in G[R]:
                    if T not in O:continue
                    num+=1
                    sigma=compose(g,invert(f))
                    if not attempt(k,tables[i],tables[b],sigma):
                        fail+=1
                        sol=solve(A,reps[b],sigma)
                        if fail<=3 or sol is None:print('PAIR FAIL',A[:3],reps[b][:3],sigma,sol,flush=True)
                        if sol is None:return
        print(k,n,'phase survivors',num,'pair failed',fail,flush=True)
if __name__=='__main__':
    import sys
    search(*map(int,sys.argv[1:]))
