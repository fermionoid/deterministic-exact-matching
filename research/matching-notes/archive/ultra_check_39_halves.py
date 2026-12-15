"""Classify two-rail matchings via the two phase-induced pairings."""
from itertools import permutations,combinations
from functools import lru_cache
from collections import Counter,defaultdict

@lru_cache(None)
def pairings(V):
    if not V:return ((),)
    return tuple(((V[0],x),)+T for x in V[1:] for T in pairings(tuple(v for v in V[1:] if v!=x)))
def tree(M):
    T=[{i} for i in range(len(M))]
    for i,(u,v) in enumerate(M):
        for j,(a,b) in enumerate(M[:i]):
            if (u<a<v)!=(u<b<v):
                x=next(Q for Q in T if i in Q)
                y=next(Q for Q in T if j in Q)
                if x==y:return False
                x.update(y);T.remove(y)
    return len(T)==1

def half(n,k,mode='strong'):
    dupli=set()
    for inners in combinations(range(n),n-k):
        for M in pairings(inners):
            if any(min(v-u,n-v+u)<=min(2,(n-1)//2) for u,v in M):continue
            if mode!='strong' and n==4 and M:continue
            forms=[tuple(sorted(tuple(sorted(((i*s+t)%n,(j*s+t)%n))) for i,j in M)) for s in (1,-1) for t in range(n)]
            H=min(forms)
            if H in dupli:continue
            dupli.add(H)
            if mode=='strong' and any(d-2*sum((x-a)%n<d and (y-a)%n<d for x,y in H)<2
                    for d in range(2,n-1) for a in range(n)):continue
            P=tuple(i for i in range(n) if i not in {x for e in H for x in e})
            f={x:y for e in H for x,y in (e,e[::-1])}
            R=[]
            for s in (0,1):
                rem=set(P); pairs=[];used=set()
                while rem:
                    u=min(rem);rem.remove(u)
                    v=(u+(1 if u%2==s else -1))%n
                    while v in f:
                        used.update((v,f[v]));v=f[v]
                        v=(v+(1 if v%2==s else -1))%n
                    rem.remove(v)
                    pairs.append((P.index(u),P.index(v)))
                if len(used)!=n-k:break
                R.append(tuple(pairs))
            if len(R)!=2:continue
            ok=tuple(Q for Q in pairings(tuple(range(k))) if tree(H+tuple((P[i],P[j]) for i,j in Q)))
            if ok:yield (n,H,P,tuple(R),ok)

def local(A,S):
    n,H,P,_,_=A
    return tuple(sorted([x for i,e in enumerate(H) if i in S for x in e]+[P[i-len(H)] for i in S if i>=len(H)]))

def alternating(L):
    return all((u-v)%2 for u,v in zip(L,L[1:]+L[:1]))

def solve(A,B,sigma):
    n,H,P,_,_=A;m,J,Q,_,_=B
    k=len(P)
    def subsets(A):
        n,H,P,_,_=A
        W=defaultdict(list)
        for S in range(1<<(len(H)+len(P))):
            if alternating(local(A,[i for i in range(len(H)+len(P)) if S>>i&1])):
                W[S>>len(H)].append(S&((1<<len(H))-1))
        return W
    U,V=subsets(A),subsets(B)
    full=(1<<(k+len(H)+len(J)))-1
    good=[]
    for T in U:
        X=sum(1<<sigma[i] for i in range(k) if T>>i&1)
        for i in U[T]:
            for j in V.get(X,()):
                S=T|(i<<k)|(j<<(k+len(H)))
                if S not in (0,full):good.append(S)
    @lru_cache(None)
    def visit(S):
        if not S:return ()
        for G in good:
            if G&S==G and G&S&-S:
                part=visit(S^G)
                if part!=None:return (G,)+part
        return None
    return visit(full)

def relabel(R,s):
    return tuple(sorted(tuple(sorted((s[a],s[b]))) for a,b in R))

def scan(k,maxn,mode='strong',limit=3):
    H=[]
    for n in range(k,maxn+1,2):
        U=list(half(n,k,mode))
        print('half',k,n,len(U),Counter((A[3][0]==A[3][1],len(A[4])) for A in U),flush=True)
        H+=U
    total=Counter();yes=[]
    for i,A in enumerate(H):
        for B in H[:i+1]:
            for S in permutations(range(k)):
                if any(relabel(R,S) not in B[4] for R in A[3]):continue
                inv=tuple(S.index(i) for i in range(k))
                if any(relabel(R,inv) not in A[4] for R in B[3]):continue
                part=solve(A,B,S)
                total[A[0],B[0],bool(part)]+=1
                if part is None:
                    yes.append((A,B,S))
                    if total[A[0],B[0],False]<=limit:print('indecomp',A[:3],B[:3],S,flush=True)
    print('only phase-tree survivors',dict(total),flush=True)
    return yes
if __name__=='__main__':
    import sys
    scan(int(sys.argv[1]),int(sys.argv[2]),*sys.argv[3:])
