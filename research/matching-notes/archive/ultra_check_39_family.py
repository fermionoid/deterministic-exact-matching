"""Verify all intervals and independently enumerate exact covers on the four-bridge family."""
from itertools import combinations

def make(t):
    n=2*t+4
    A=[(2*i,2*i+3) for i in range(t)]
    B=[(n,n+4),(n+2,n+6)]
    bridges=[(2*t,n+1),(1,n+3),(2*t+2,n+5),(2*t+3,n+7)]
    return n,A+B+bridges

def intervals(n,E):
    assert sorted(v for e in E for v in e)==list(range(n+8))
    mate={x:y for e in E for x,y in (e,e[::-1])}
    for N,base in [(n,0),(8,n)]:
        for i in range(N):
            seen=set();out=0
            for j in range(N-1):
                x=base+(i+j)%N
                out+=-1 if mate[x] in seen else 1
                seen.add(x)
                if j:assert out>=2
def feasible(n,E):
    # Enumerate each proper group and test its complement by exact cover.
    from functools import lru_cache
    N=len(E);mask=(1<<N)-1
    valid=[]
    def alt(X):
        return all((i-j)%2 for i,j in zip(X,X[1:]+X[:1]))
    for T in range(1,mask):
        U=sorted(x for i,e in enumerate(E) if T>>i&1 for x in e)
        if alt([x for x in U if x<n]) and alt([x for x in U if x>=n]):valid.append(T)
    @lru_cache(None)
    def split(R):
        if R==0:return True
        return any(R&G==G and R&G&-R and split(R^G) for G in valid)
    assert not split(mask)
    return len(valid)
if __name__=='__main__':
    for t in list(range(13))+[25,100,500]:
        n,E=make(t)
        intervals(n,E)
        print(t,n+8,feasible(n,E) if t<=12 else 'intervals only',flush=True)
