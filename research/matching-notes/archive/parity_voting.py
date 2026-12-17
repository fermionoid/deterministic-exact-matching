"""Recover a parity optimum by taking a majority of cheap pinned optima."""
from projective_atlas import *
import sys

def deviations(r,U,Y,k):
    n,E,sig=r
    def cost(x):return sum(E[i][2] for i in members(x)),x
    P=sorted(U,key=cost)
    cheap=P[:P.index(Y)]
    seen=set()
    if len(cheap)==0:return []
    # Y pin F: first deviation avoiding F
    def visit(F,t):
        M=next((m for m in cheap if not F&~m),Y)
        if M==Y:
            seen.add(0);return
        z=Y&~M
        seen.add(z)
        if t:
            for i in members(z):
                visit(F|(1<<i),t-1)
                if 0 in seen:return
    visit(0,k)
    return sorted(seen)

def won(D,k=2,certificate=False):
    # need 2k+1 votes, each position hit by at most k
    if not D:return True
    if D[0]==0:return True
    d=2*k+1
    if len(D)<3:return False
    z=sorted(D,key=bits)
    # prune supersets
    u=[]
    for x in z:
        if not any(y&~x==0 for y in u):u.append(x)
    z=u
    def search(S,A):
        if len(S)==d:return S
        live=tuple(v for v in A if all(v&b==0 for b in ()))
        for j,w in enumerate(live):
            N=S+[w]
            p=0
            if len(N)>=k:
                for C in combinations(N,k):
                    b=C[0]
                    for e in C[1:]:b&=e
                    p|=b
            T=[x for x in live[j:] if not x&p]
            if not T and len(N)<d:continue
            c=search(N,T)
            if c:return c
        return None
    c=search([],z)
    return c if certificate else bool(c)
def attempt(r,k,stats):
    n,E,sig=r
    U=allcovers(n,E);A=Atlas(*r)
    if len(A.true[0])<2:return
    Y=max(A.true[0].values())[1]
    D=deviations(r,U,Y,k)
    stats['graphs']+=1
    if not D or not D[0]:return
    stats['nontrivial']+=1
    if won(D,2):
        stats['won5']+=1;return
    if won(D,3):
        stats['won7']+=1;return
    stats['fail']+=1
    if stats['fail']<=1:print('failed',r,Y,D,flush=True)
    return D

def run(r,t,k,seed=43513):
    rng=Random(seed);stats=Counter()
    for _ in range(t):
        n,E=project(r,rng)
        U=allcovers(n,E)
        a=build(r,n,E,U,rng)
        if a:attempt(a,k,stats)
    print(r,k,stats,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
