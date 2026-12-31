"""Full unprojected incidence-vector sum over every feasible deletion/forcing/ban combination."""
from itertools import combinations
from functools import lru_cache
from collections import Counter

def graph(ties):
    E=[]
    for a,n in [(0,4),(4,6)]:
        E.extend((a+i,a+(i+1)%n,int(i==0)) for i in range(n))
    E.append((0,4,0))
    if ties:
        E.append((0,13,0))
        E.extend((10+i,13+i,0) for i in range(3))
        E.extend([(10,14,1),(11,13,1),(10,15,1),(12,13,1)])
    return (16 if ties else 10),E

def indices(T):
    while T:
        i=(T&-T).bit_length()-1
        yield i
        T^=1<<i

def verify(k,ties,collapse=False):
    N,E=graph(ties)
    ends=[(1<<u)|(1<<v) for u,v,_ in E]
    redbits=sum(c<<i for i,(_,_,c) in enumerate(E))
    r=lambda M:(M&redbits).bit_count()
    @lru_cache(None)
    def match(V):
        if not V:return (0,)
        x=V&-V
        return tuple(M|(1<<i) for i,U in enumerate(ends) if U&x and U&V==U for M in match(V^U))
    V=(1<<N)-1
    b=[0]*len(E)
    full=match(V)
    families=Counter()
    operations=0
    for d in range(0,k+1,2):
        for D in combinations(range(N),d):
            W=V^sum(1<<i for i in D)
            allM=match(W)
            if not allM:continue
            allowed=[i for i,U in enumerate(ends) if U&W==U]
            for c in range(k-d+1):
                for changes in combinations(allowed,c):
                    Z=sum(1<<i for i in changes)
                    byfixed={}
                    for M in allM:byfixed.setdefault(M&Z,[]).append(M)
                    for fixed,L in byfixed.items():
                        # One operation: delete D, force fixed and ban Z-fixed.
                        operations+=1
                        lo=min(map(r,L));hi=max(map(r,L))
                        for level in ([lo] if collapse and hi==lo else [lo,hi]):
                            A=tuple(sorted(M for M in L if r(M)==level))
                            if len(A)>1:
                                assert ties and len(A)==2 and A[0]^A[1]==sum(1<<i for i in [13,14,15,16,17,18])
                                chosen=next(M for M in A if M>>15&1)
                            else:chosen=A[0]
                            families[A,chosen]+=1
                            for i in indices(chosen):b[i]+=1
    score=lambda M:sum(b[i] for i in indices(M))
    s=sum(families.values())
    both=0
    for (A,chosen),mult in families.items():
        assert all(score(chosen)>score(M) for M in A if M!=chosen)
        if len(A)>1:both+=mult
    if ties:
        assert both>0
        assert sum(b[j] for j in (14,15,16))-sum(b[j] for j in (13,17,18))==3*both
    for start,stop in [(0,4),(4,10)]:
        assert sum(b[start:stop:2])==sum(b[start+1:stop:2])
    left=[0,2,5,7,9]+([10,11,12] if ties else [])
    right=sorted(set(range(N))-set(left))
    def sign(M):
        partner={}
        for j in indices(M):
            u,v,_=E[j]
            partner[u]=v;partner[v]=u
        perm=[right.index(partner[a]) for a in left]
        return (-1)**sum(a>b for a,b in combinations(perm,2))
    mids=[M for M in full if r(M)==1]
    assert len(mids)==2 and sign(mids[0])==-sign(mids[1]) and score(mids[0])==score(mids[1])
    print('k',k,'H',ties,'collapse',collapse,'ops',operations,'s',s,'ties',both,'b',b,
          'target scores',[(sign(M),score(M)) for M in mids],flush=True)
    if k==0:print('full PMs',[(list(indices(M)),r(M),sign(M)) for M in full])
    if k==1 and ties and not collapse:
        assert b[10]==b[11]==0 and s==2*(1+len(E)+17)

if __name__=='__main__':
    for H in (False,True):
        for k in range(5):verify(k,H)
    for k in range(3):verify(k,True,True)
