from ultra_check_47_common import *
def make(connections=((10,12),(11,13),(14,12),(15,13))):
    X,Y,Z=[(0,10,11),(1,12,13),(2,14,15)]
    E=[e for e in pet() if e not in [(0,1),(1,2)]]+list(connections)
    E+=list(combinations(X,2))+list(combinations(Y,2))+list(combinations(Z,2))
    return E,[mask(t) for t in [X,Y,Z]]
def check(E,sets,verbose=True):
    m=len(E);n=1+max(map(max,E));C=[cut(E,S) for S in sets];P=pms(n,E)
    code=lambda p:tuple((p&c).bit_count()//2 for c in C)
    cost=lambda p:2*code(p)[1]-code(p)[0]-code(p)[2]
    U=[p for p in P if cost(p)<=1];F=[p for p in P if code(p)==(0,0,0)]
    if verbose:print(E,Counter(map(code,P)),len(F),len(rank(F)),len(rank(U)),len(rank(P)))
    assert min(map(cost,P))==0
    K=mask(range(13))
    core=lambda p:(p&K)|(int(bool(p&mask([13,14])))<<13)|(int(bool(p&mask([15,16])))<<14)
    split={}
    for p in F:split.setdefault(core(p),p)
    assert len(split)==6
    B=[sum(p>>j&1 for p in split.values())//2 for j in range(m)]
    assert all(sum(p>>j&1 for p in split.values())%2==0 for j in range(m))
    b=mask(i for i,v in enumerate(B) if v%2)
    if len(rank(U+[b]))==len(rank(U)):print('killed');return
    p1=next(p for p in U if code(p)==(1,1,0));p2=next(p for p in U if code(p)==(0,1,1))
    JF=F+[p1,p2]
    common=[]
    for S in range(1,1<<n,2):
        if S.bit_count()%2==0 or S.bit_count() in (1,n-1):continue
        T=cut(E,S)
        if all((p&T).bit_count()==1 for p in JF):common.append(T)
    J=[p for p in P if all((p&T).bit_count()==1 for T in common)]
    if not lattice([row(p,m) for p in J],B): print('not lattice',len(J),len(common));return
    q=functionals(m,P,[(p,0) for p in U]+[(b,1)])[0]
    print('found',len(J),len(common),B,tuple(bits(q)),tuple(split.values()),p1,p2,Counter((code(p),(p&q).bit_count()%2) for p in P),flush=True)
    return True
if __name__=='__main__':check(*make())
