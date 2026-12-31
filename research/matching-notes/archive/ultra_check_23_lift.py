"""Expansion and multiplicity tests independent of costs and matching code."""
from collections import Counter
from itertools import combinations, product


def endpoints(n):
    a=lambda k: 2*(k%n)
    b=lambda k: 2*(k%n)+1
    return a,b


def walk(s,t,interior):
    w=[s]
    for x,y in interior:w.extend([x,y])
    w.append(t)
    return list(zip(w[::2],w[1::2]))


def verify(n,i,j,q,r,layout=((),(),(),())):
    assert i<j<q<r<=i+n
    a,b=endpoints(n)
    X=[(a(k),b(k)) for k in range(n)]
    Y=[(b(k),a(k+1)) for k in range(n)]
    ext=sorted({tuple(sorted(e)) for internal in layout for e in internal})
    X0=X+ext
    Y0=Y+ext
    L=[(a(i+1),a(q)), (b(i),b(q)), (a(j+1),a(r)), (b(j),b(r))]
    paths=[walk(u,v,s) for (u,v),s in zip(L,layout)]
    def match(k,l):
        # No prescribed formula for filling cycle points. Match consecutively in the gaps.
        red=paths[k]+paths[l]
        occ=[v for e in red for v in e]
        assert len(occ)==len(set(occ))
        red.extend(e for e in ext if e[0] not in occ)
        on=sorted(v for v in occ if v<2*n)
        assert len(on)==4
        for h,t in zip(on,on[1:]+[on[0]+2*n]):
            assert (t-h)%2==1
            red.extend((u%(2*n),(u+1)%(2*n)) for u in range(h+1,t,2))
        assert sorted(v for e in red for v in e)==list(range(2*n))+sorted(v for e in ext for v in e)
        return red
    F=match(0,3)
    G=match(1,2)
    c=lambda edges:Counter(tuple(sorted(x)) for x in edges)
    def yset(A,B,C,D):
        return c([Y[t%n] for t in list(range(A,B))+list(range(C,D))])
    assert c(F)&c(Y)==yset(i+1,j,q,r)
    assert c(G)&c(Y)==yset(j+1,q,r,i+n)
    def xset(A,B,C,D):
        return c([X[t%n] for t in list(range(A,B))+list(range(C,D))])
    assert c(F)&c(X)==xset(j+1,q,r+1,i+n+1)
    assert c(G)&c(X)==xset(i+1,j+1,q+1,r)
    goal=c(X0+Y0)
    goal.subtract(c([Y[i%n],Y[j%n],X[q%n],X[r%n]]))
    for seq,new in zip(layout,paths):
        goal.subtract(c(seq))
        goal.update(c(new))
    assert all(t>=0 for t in goal.values()) and +goal==c(F+G)
    return q==j+1,r==i+n


def lifts():
    tally=Counter()
    for n in range(3,17):
        # Previous and next boundary around i<j may coincide modulo n when k=3.
        for i in range(n):
            for j,y,z in ((j,y,z) for j in range(i+1,i+n-1)
                          for y in range(j+1,i+n) for z in range(y,i+n)):
                # Boundaries i,j,y,...,z. The block before i is [z-n+1,i].
                # Compute q and r solely by testing exclusion modulo n.
                I={t%n for t in range(z-n+1,j+1)}
                J={t%n for t in range(i+1,y+1)}
                for q in range(i+1,i+n):
                    if q%n in I:continue
                    for r in range(j+1,j+n):
                        if r%n in J or q>=r:continue
                        assert j<q<r<=i+n
                        key=verify(n,i,j,q,r)
                        tally[key]+=1
                        if j>=n:tally['wrap']+=1
                        if j==i+1:tally['middle single']+=1
                        if y==z:tally['three']+=1
    print('adjacent lift checks',tally)


def cyclic():
    counter=Counter()
    for n in range(3,9):
        for k in range(3,n+1):
            for rest in combinations(range(1,n),k-1):
                h=(0,)+rest
                g=(h[-1]-n,)+h+(n,)
                sets=[range(g[a+2]+1,g[a]+n+1) for a in range(k)]
                for q in product(*sets):
                    rises=sum(x<y for x,y in zip(q,q[1:]+(q[0]+n,)))
                    assert rises>0
                    counter[rises]+=1
    print('cyclic choices, by ascents',counter)


def external():
    n=5
    e=[(2*n+2*i,2*n+2*i+1) for i in range(14)]
    rev=lambda t:[x[::-1] for x in reversed(t)]
    count=0
    # An A pair may share its ordered interior in either orientation. Likewise B.
    for i in range(n):
        for j,q,r in combinations(range(i+1,i+n+1),3):
            for left,right,flipA,flipB in product(range(4),range(4),range(2),range(2)):
                s=e[:left]
                t=e[4:4+right]
                layout=([e[8]]+s+[e[9]], [e[10]]+t, [e[11]]+(rev(s) if flipA else s),
                        (rev(t) if flipB else t)+[e[12],e[13]])
                verify(n,i,j,q,r,layout)
                count+=1
    print('long exterior routes',count)


if __name__=='__main__':
    cyclic()
    external()
    lifts()
