from ultra_check_39_profile import *
def normalize(P,Q,k):
    f={i:j for pair in P for i,j in (pair,pair[::-1])}
    g={i:j for pair in Q for i,j in (pair,pair[::-1])}
    seq=[0]
    for j in range(k-1):seq.append((g if j%2 else f)[seq[-1]])
    assert len(set(seq))==k
    return tuple(seq)
def invert(t):return tuple(t.index(i) for i in range(len(t)))
def compose(f,g):return tuple(f[i] for i in g)
def scan_overlay(k,nmax):
    F=[];G=defaultdict(list);reps=[]
    @lru_cache(None)
    def prof(i):return project(reps[i])
    @lru_cache(None)
    def transport(i,s):
        return frozenset(image(P,s) for P in prof(i))
    cnt=Counter();num=0
    for n in range(k,nmax+1,2):
        shapes=list(sides(n,k))
        print('n',n,'sides',len(shapes),flush=True)
        for A in shapes:
            i=len(reps);reps.append(A)
            F=[]
            for Q in A[4]:
                f=normalize(A[3][0],Q,k)
                R=relabel(A[3][1],invert(f))
                O=frozenset(relabel(z,invert(f)) for z in A[4])
                F.append((i,f,R,O))
            for j,f,R,O in F:
                # In a common labelling A0=(01,23,...), Q_A=(12,34,...).
                # B0=Q_A, Q_B=A0. Up to k symmetries of the coloured cycle.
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
                    if prof(i) is None or prof(b) is None:continue
                    X=transport(i,invert(f));Y=transport(b,invert(g))
                    if X.isdisjoint(Y):
                        sigma=compose(g,invert(f))
                        print('FOUND',k,A[:3],reps[b][:3],sigma,flush=True)
                        assert solve(A,reps[b],sigma)==None
                        return
                    cnt[min(len(P) for P in X&Y)]+=1
        print('n',n,'phase survivors so far',num,'min port groups',dict(cnt),'tested profiles',prof.cache_info(),flush=True)
if __name__=='__main__':
    import sys
    scan_overlay(*map(int,sys.argv[1:]))
