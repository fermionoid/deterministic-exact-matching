"""Exact adversarial examples for true_gap: stronger variants that fail."""
from fractions import Fraction as F
from itertools import combinations
from ultra_check_64_layers import pm, case


def physical(k):
    # k denotes the offset budget, 16/k the grid spacing.
    s = F(16,k)
    p = 3*k//8
    n = 12*p+4
    x, y = n-2, n-1
    u, v0 = n-4, n-3
    edges = [frozenset(uv) for uv in [(x,y),(x,u),(u,v0),(v0,y)]]
    first = list(range(6*p))
    second = list(range(6*p,12*p))
    cuts = {}
    for leg, length in ((first,s*7/12), (second,s/2)):
        path = [x]+leg+[y]
        edges.extend(frozenset(pair) for pair in zip(path,path[1:]))
        for j in range(0,len(leg),6):
            for sub in [(0,1,4),(2,3,5)]:
                cuts[frozenset(leg[j+i] for i in sub)] = length
    cap = frozenset(second+[y])
    cuts[cap] = s/2
    v = frozenset(range(n))
    solutions = list(pm(v,range(len(edges)),edges))
    assert len(solutions)==4
    fee = [sum(z for t,z in cuts.items() if len(uv&t)==1) for uv in edges]
    fee[1] += 16
    low = sum(cuts.values())
    bycost = {sum(fee[i] for i in q)-low:q for q in solutions}
    assert sorted(bycost)==[0,12,14,16]
    for q in solutions:
        assert sum(len(edges[e]&cap)==1 for e in q)==1
    observed=[]
    for theta in [s/4,s*13/24,s*5/6]:
        selected=[]
        for c,z in cuts.items():
            start = s/2 if c<cap else 0
            if start<theta<start+z:
                selected.append(c)
        found=[]
        for price,q in bycost.items():
            sizes=[sum(len(edges[e]&t)==1 for e in q) for t in selected]
            occ=sum(i for i in sizes if i>1)
            assert occ in (0,9*k//4)
            if occ<=2*k:
                found.append(int(price))
        observed.append(sorted(found))
    assert observed==[[0,12,16],[0,16],[0,14,16]]
    ans=case(v,edges,cuts,[0]*n,[16*(e==1) for e in range(len(edges))],{},s,1)
    assert sorted(price-low for price in ans)==[0,12,14,16]
    print("K",k,"vertices",n,"per interval",observed,"union",sorted(bycost))


def nominal():
    D = 16
    s = F(1,2*10**44*D**9)
    k = D/s
    assert k.denominator==1 and k%8==0
    p=3*k//8
    assert 4*p*s*7/12==14 and 4*p*s/2==12 and 6*p>2*k
    print("formal theorem K",k,"p",p,"incidence",6*p,"cap",2*k)


def clean():
    for n in (6,8,10):
        v=frozenset(range(n))
        shore=frozenset(range(3))
        edges=list(map(frozenset,combinations(v,2)))
        qs=list(pm(v,range(len(edges)),edges))
        valid=[q for q in qs if sum(len(edges[e]&shore)==1 for e in q)==1]
        assert len(set().union(*valid))==len(edges) and len(qs)>len(valid)
        for b in [shore,v-shore]:
            f=edges.index(frozenset(sorted(b)[:2]))
            incoming={e for q in valid if f in q for e in q if len(edges[e]&b)==1}
            assert len(incoming)==(len(b)-2)*(n-len(b))
            print("K_graph",n,"bag",len(b),"reuses",len(incoming),
                  "PM",len(qs),"clean valid",len(valid))


def anchor():
    # The old laminar tree has one cut of price one and all point prices zero.
    t={0,1,4}
    def price(i,j):
        return int((i in t)!=(j in t))
    b={0,1,2}
    real = price(0,1)+price(2,3)
    def synthetic(p):
        return abs(len(b&t)%2-int(p in t))+price(p,3)
    assert real==synthetic(2)==0 and synthetic(0)==2
    print("real",real,"correct",synthetic(2),"wrong",synthetic(0))



def sample_tables():
    # Grid measured in thirds of the threshold. Enumerate every possible
    # true spectrum and all its qualified subtables, then every second table.
    def subtables(X):
        for j in range(1,len(X)+1):
            for T in combinations(X,j):
                if all(x in T or any(a<x<b and b-a<=3 for a,b in zip(T,T[1:]))
                       for x in X):
                    yield T
    def check(X,T):
        assert set(T)<=set(X) and T[0]==X[0] and T[-1]==X[-1]
        for a,b in zip(T,T[1:]):
            if b-a>3:
                assert not any(a<x<b for x in X)
        for a,b in zip(X,X[1:]):
            if b-a>=3:
                assert a in T and b in T
    def add(X,Y):
        return tuple(sorted({x+y for x in X for y in Y}))
    small=[]
    accepted=twice=0
    for m in range(1,1<<10):
        X=tuple(i for i in range(10) if m & (1<<i))
        for T in subtables(X):
            check(X,T)
            accepted+=1
            if X[-1]<6:
                small.append((X,T))
            for U in subtables(T):
                check(X,U)
                twice+=1
    for X,T in small:
        for Y,U in small:
            check(add(X,Y),add(T,U))
    print("qualified tables",accepted,"twice",twice,"sums",len(small)**2)

if __name__=="__main__":
    sample_tables()
    nominal()
    for k in (8,16,24):
        physical(k)
    clean()
    anchor()
