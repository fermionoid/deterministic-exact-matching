"""Shared endpoint path reductions for two step cycles."""
from functools import lru_cache
from peter_pf import gcd,oddgap
def folded(n,s):
    m=n//2
    return tuple(abs((s*i+m)%n-m) for i in range(1,m+1))
def pairs(A,B):
    F={frozenset(t) for t in zip(A,A[1:])}
    return [t for t in zip(B,B[1:]) if frozenset(t) in F]
def small(B):
    n=len(B)
    @lru_cache(None)
    def f(C):
        A=sorted(C)
        if not A:return n+2
        if C[-1]==A[-1]:return 1
        return min((2+f(tuple(b for b in C if b not in t)) for t in pairs(A,C)),default=n+2)
    return f(B),f.cache_info().currsize
if __name__=="__main__":
 for n in range(3,82,2):
    bad=[];mx=0
    for s in range(1,n//2+1):
        if gcd(n,s)>1 or min(pow(s,-1,n),n-pow(s,-1,n))<s:continue
        g=oddgap(n,s);z,l=small(folded(n,s));mx=max(mx,l)
        if z!=g:bad.append((s,g,z))
    print(n,mx,bad[:4],flush=True)
