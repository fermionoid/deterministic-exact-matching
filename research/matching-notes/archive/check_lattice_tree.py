from check_tree_cycle import case, all_pm
from tree_lattice import Rows, generators, promise
from random import Random
from collections import Counter

def trial(n,E,H,C):
    U=[(w,sum(1<<i for i in M)) for w,p,M in all_pm(n,E)]
    U.sort()
    a,b=U[0][0],U[1][0]
    p,q=sorted(sum(E[j][2] for j in H[s::2]) for s in (0,1))
    try:L=generators(n,E,H)
    except ValueError:
        assert (a,b)!=(p,q)
        C['reject']+=1
        return
    assert (a,b)==(p,q)
    C['cases']+=1
    C['strict']+=int(p!=q)
    C['PM']+=len(U)
    C['keep']+=len(L)
    seen=set(U)
    B=Rows();k=0
    for w,M in U:
        while k<len(L) and L[k][0]<=w:
            cost,chosen=L[k]
            r=sum(1<<j for j in chosen)
            assert (cost,r) in seen
            assert sorted(v for j in chosen for v in E[j][:2])==list(range(n))
            assert B.add(r)
            k+=1
        assert not B.add(M,False),(n,E,H,L,w,M)
    assert k==len(L)

if __name__=='__main__':
    rng=Random(5824)
    C=Counter()
    for j in range(410):
        n=2*rng.randint(1,6)
        E=case(n,rng,j)
        z=1<<rng.choice([0,0,17,167]) if j%4 else 0
        if j%5:
            E=[(a,b,w+(z if i==1 else (z*rng.randint(1,6) if i>=n else 0)),t) for i,(a,b,w,t) in enumerate(E)]
        else:
            E=[(a,b,w+(rng.randint(-14,14)),t) for a,b,w,t in E]
        I=list(range(len(E)))
        rng.shuffle(I)
        H=[I.index(i) for i in range(n)]
        F=[E[i] for i in I]
        trial(n,F,H,C)
    print(C,flush=True)
