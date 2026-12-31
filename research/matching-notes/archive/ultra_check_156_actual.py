"""Seek cancellation in the exact output of the frozen implementation."""
from itertools import permutations,product,combinations
from random import Random
from double_word import build_word
def search():
    rng=Random(156)
    for n,trials in [(2,10000),(4,10000),(6,20000),(8,20000)]:
        for run in range(trials):
            V=list(range(2*n));rng.shuffle(V)
            a,b=V[:n],V[n:]
            J=[(a[i],b[i])for i in range(n)]+[(a[i],b[(i+1)%n])for i in range(n)]
            cc=rng.randint(0,n); C=[int(i<cc)for i in range(n)]
            D=C[:];rng.shuffle(D);C+=D
            E=[t[::rng.choice([-1,1])]+(c,)for t,c in zip(J,C)]
            js=list(range(2*n));rng.shuffle(js)
            E=[E[i]for i in js]
            W=build_word(2*n,E,cc)
            M=[tuple(i for i,j in enumerate(js) if j//n==b)for b in range(2)]
            S,T=(W.lift(l)for l in M)
            # Compare both coordinate sums. Common entries do not matter.
            ds=S-T;dt=T-S
            F=[0,0]
            for k,j in enumerate(W.word):
                if j in ds:F[k%2]+=k//2
                elif j in dt:F[k%2]-=k//2
            if F==[0,0]:
                print('HIT',2*n,E,cc,M,W.size,W.d,flush=True)
                return
        print('no hit',n,trials,flush=True)
if __name__=='__main__':search()
