"""Canonical single-order tables and paired orders. No project imports."""
from itertools import permutations,combinations

def prepare(n):
    m=n//2
    W=[sum(1<<((i+j)%n) for j in range(m)) for i in range(n)]
    C=[(m+1)*i%n for i in range(n)]
    def delta(i,j):
        return min(abs(i-j),n-abs(i-j))
    for i,j in combinations(range(n),2):
        assert sum((w>>i&1)!=(w>>j&1) for w in W)==2*delta(i,j)
    tab=[]
    # Single-order sets, all d follow from the maximum occupancy.
    for X in range(1<<n):
        b=[(w&X).bit_count() for w in W]
        assert sum(b)==m*X.bit_count()
        tab.append(max(b))
        if X.bit_count()%2 or not 2<=X.bit_count()<2*m: continue
        d=X.bit_count()//2
        I=[i for i in range(n) if X>>i&1]
        A=sum(delta(i,j) for i,j in combinations(I,2))
        assert 2*A==n*d*d-sum((z-d)**2 for z in b)
        assert 2*A<=n*d*d-d
        assert (2*A==n*d*d-d)==(max(b)<=d)
        # Enumerate actual matchings in the step-(m+1) cycle.
        edge=[(1<<i)|(1<<j) for i,j in zip(C,C[1:]+C[:1])]
        covers=[s for s in combinations(edge,d) if sum(s)==X and all((z&X)==z for z in s)
                and all(not (i&j) for i,j in combinations(s,2))]
        assert len(covers)==int(max(b)<=d)
        # Window W'_i in the manuscript starts one original step forward.
        y=[d-(X&W[C[(j+1)%n]]).bit_count() for j in range(n)]
        assert all(y[j]+y[(j+1)%n]==(X>>i&1) for j,i in enumerate(C))
    return tab

def sweep(n):
    m=n//2
    tab=prepare(n)
    candidates=[(d,[u for u,t in enumerate(tab) if t<=d and u.bit_count()==2*d],
                  [u for u,t in enumerate(tab) if t<=d and u.bit_count()==2*d-1])
                for d in range(1,m)]
    cnt=[[0,0] for _ in range(m)]
    # The second order is represented by positions of the original labels.
    for b in permutations(range(1,n)):
        if b[0]>b[-1]:continue
        trans=[0]
        for j in (0,)+b:
            t=1<<j
            trans+= [x|t for x in trans]
        for d,top,low in candidates:
            cnt[d][any(tab[trans[x]]<=d for x in top)]+=1
            must=(1<<n)-1
            for x in low:
                if tab[trans[x]]<=d:must&=x
                if not must:break
            assert not must,(n,b,d,must)
    print(n,'d, NO, YES',[(d,*cnt[d]) for d in range(1,m)])

if __name__=='__main__':
    for n in (5,7,9):
        sweep(n)
    W=prepare(9)
    triple=sum(1<<(5*j%9) for j in (1,4,7))
    assert W[triple]==2 and all(W[triple|1<<j]>2 for j in range(9) if not triple>>j&1)
    print("D=9 non-augmentable example OK")

