from itertools import permutations
from random import Random

def chart(P):
    n = len(P)
    res={}
    for x in range(1<<(n-1)):
        m = x^((1<<(n-1))-1)
        c = 1^m.bit_count()%2
        # Directly order all odd subsets
        S = x + ((1-x.bit_count()%2)<<(n-1))
        R=Q=0;h=0
        for j,i in enumerate(P):
            if S>>j&1:
                if (j-h)%2:Q|=1<<i
                R|=1<<i
                h+=1
        if 2*Q.bit_count()>h:
            Q^=R
        res[R]=Q
    return res

def compare(n,P,A):
    B=chart(P); H={};G={}
    for R,Q in A.items():
        if B[R]==Q:
            k=R.bit_count()-2*Q.bit_count()
            if not Q:G[k]=R
            H[k]=(R,Q)
    for k in H.keys()-G.keys():
        return P,k,H[k],list(sorted(G)),list(sorted(H))
def scan():
    g=Random(71368)
    for n in range(3,20,2):
        A=chart(tuple(range(n)))
        for p in (permutations(range(1,n)) if n<=9 else (g.sample(range(1,n),n-1) for _ in range(1200))):
            if p[0]>p[-1]:continue
            r=compare(n,(0,)+tuple(p),A)
            if r:
                print("gap",n,r);return
        print("pass",n,flush=True)
if __name__=='__main__':scan()
