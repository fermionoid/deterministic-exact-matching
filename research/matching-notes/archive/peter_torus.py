"""Test exact spectra of two odd cycles with one quotient step."""
from math import gcd
from odd_gap_search import rows
def gap(n,s):
    return min((max(a,b),a,b) for a in range(1,n,2) for b in range(1,a+1,2) if (a+s*b)%n==0 or (a-s*b)%n==0 or (b+s*a)%n==0 or (b-s*a)%n==0)
def witnesses(n,s):
    j=pow(s,-1,n)
    for d in range(n//2+1):
        k=n-2*d
        cnt=0
        for T in rows(n,k):
            if T[0]:break
            U=sorted(i*j%n for i in T)
            if all((a-b)&1 for a,b in zip(U,U[1:]+[n])):
                yield d,T
                break
def check(N):
    for n in range(3,N+1,2):
        total=0
        for s in range(1,n//2+1):
            if gcd(n,s)!=1 or min(pow(s,-1,n),n-pow(s,-1,n))<s:continue
            g=gap(n,s)
            expect={d for d in range(n//2+1) if not d%2 or d>=g[0]}
            w=dict(witnesses(n,s))
            total+=1
            if w.keys()!=expect:
                print(n,s,g,'ex',expect-w.keys(),'miss',w.keys()-expect,flush=True)
        print('tested',n,total,flush=True)
if __name__=='__main__':check(63)
