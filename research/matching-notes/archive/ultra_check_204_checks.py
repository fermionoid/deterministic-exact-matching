"""Local exact checks for common_skew_tests. No mainline code or dependencies."""
from itertools import product
from fractions import Fraction as Q
from collections import Counter
from math import prod


def petersen():
    ring=[(i,(i+1)%5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]
    E=ring+[(i,i+5) for i in range(5)]
    def enumerate_pm(R):
        if not R:
            yield []
            return
        v=min(R)
        for u,w in E:
            if u in R and w in R and v in (u,w):
                for Z in enumerate_pm(R-{u,w}):
                    yield [(u,w)]+Z
    pm=list(enumerate_pm(set(range(10))))
    score=lambda M:sum(x<5 and y<5 for x,y in M)
    pm.sort(key=score)
    assert list(map(score,pm))==[0,2,2,2,2,2]
    types=Counter()
    for companion0,companion5,detour in product(range(3),range(3),range(2)):
        # p,q' are auxiliary local terminals 10,11. Split each of 0 and 5
        # as v--(v+12)--(v+13). Include the new links, even if never used.
        sides={0:companion0,5:companion5}
        endpoints={}
        for v in sides:
            nb=sorted([b if a==v else a for a,b in E if v in (a,b)]+[10+v//5])
            group={nb[0],nb[1+sides[v]]}
            for y in nb:
                endpoints[v,y]=v if y in group else v+13
        def port(x,y):
            return endpoints.get((x,y),x)
        def lift(arcs):
            lifted=[(port(a,b),port(b,a)) for a,b in arcs]
            for v in sides:
                enter,= [b for a,b in lifted if b in (v,v+13)]
                leave,= [a for a,b in lifted if a in (v,v+13)]
                if enter==leave:
                    other=v if enter!=v else v+13
                    lifted.extend([(other,v+12),(v+12,other)])
                else:
                    lifted.extend([(enter,v+12),(v+12,leave)])
            V=set(range(12))|{12,13,17,18}
            assert len(lifted)==len(V)
            assert {a for a,b in lifted}=={b for a,b in lifted}==V
            return lifted
        def twice(M):
            return list(M)+[(y,x) for x,y in M]
        def projected(Y):
            return Counter(tuple(sorted(e)) for e in Y) # double the projection
        lifted=[]
        for M in pm:
            cur=M+[(10,11)]
            if detour and (0,5) in M:
                cur=[e for e in M if e!=(0,5)]+[(0,10),(11,5)]
            W=lift(twice(cur))
            assert set(W)=={(y,x) for x,y in W}
            lifted.append(projected(W))
        for d0,d1 in product((0,1),repeat=2):
            selected=[(y,x) if (d0 if x<5 else d1) else (x,y) for x,y in ring]
            Z=lift(selected+twice([(10,11)]))
            Zrev=lift([(y,x) for x,y in selected]+twice([(10,11)]))
            assert set(Zrev)=={(y,x) for x,y in Z}
            length=sum((y,x) not in Z for x,y in Z)
            assert 10<=length<=14
            types[length]+=1
            proj=projected(Z)
            for e in set(proj).union(*lifted):
                # 4 z = sum of five costly matchings - cheap matching
                assert 4*proj[e]==sum(M[e] for M in lifted[1:])-lifted[0][e]
    print("split / detour / orientation, counts by active length",dict(types))


def probabilities(N):
    lim=N//8
    b=N//10
    # All possible pairs (B,b_j) represented without enumerating the sets.
    sizes=range(2,b+1,4)
    others=sorted({sum(Z) for Z in product(sizes,repeat=3)})
    low=Q(1)
    high=Q(0)
    checked=0
    for k in range(lim+1):
        n=N-k
        for a in range(k+1):
            w=N-2*a
            rho=Q(w,2*n)
            assert Q(3,7)<=rho<=Q(4,7)
            p=(4*rho-Q(5,4))/3
            assert 0<=p<=1 and Q(5,16)+3*p/4==rho
            for size,rest in product(sizes,others):
                m=Q(w,2)-Q(5*size,4)
                assert m.denominator==1 and 0<=m<=n-size
                outside=n-rest-size
                q=(m-p*rest)/outside
                assert 0<=q<=1 and 5*size+4*m==2*w
                assert q-rho==(Q(5,4)-rho)*(rest-3*size)/(3*outside)
                low=min(q,low);high=max(q,high)
                checked+=1
    # Verify the pattern law including all one-block restrictions.
    f=lambda x,j:prod(x-i for i in range(j))
    law=lambda k,a:f(Q(N,2),a)*f(Q(N,2),k-a)/f(N,k)
    for j in range(lim+1):
        for a in range(j+1):
            assert law(j,a)==law(j+1,a)+law(j+1,a+1)
            assert law(j+1,a+1)/law(j,a)==(Q(N,2)-a)/(N-j)
    print("N",N,"case count",checked,"q range",low,high)


if __name__=="__main__":
    petersen()
    for N in (81,225,401):
        probabilities(N)

