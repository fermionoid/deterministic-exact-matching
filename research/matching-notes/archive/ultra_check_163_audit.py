"""Independent checks for the thin signed matching argument. Standard library."""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations,combinations_with_replacement,product
from random import Random
from math import prod
S=Counter()

def bits(x):
    while x:
        y=x&-x
        yield y.bit_length()-1
        x-=y

def initial(F):
    C=Counter()
    for mask,sign in F.items():
        y=mask
        while True:
            C[y]+=sign
            if not y:break
            y=(y-1)&mask
    j,X=min((x.bit_count(),x) for x,v in C.items() if v)
    h=len(F);D=Fraction(h,2**j)
    c=C[X]
    assert D>=abs(c)>=1
    return j,D,X,c

def mat_rank(rows):
    piv={}
    for row in rows:
        a=list(map(Fraction,row))
        for i in range(len(a)):
            x=a[i]
            if not x:continue
            if i not in piv:
                piv[i]=[v/x for v in a];break
            a=[v-x*w for v,w in zip(a,piv[i])]
    return len(piv)

def fiber(a,neg,d,F):
    j,D,X,c=initial(F)
    S['fibers']+=1
    if j==0:return
    S['positive order']+=1
    S['max j fiber']=max(S['max j fiber'],j)
    inside=list(bits(X));outside=[i for i in range(len(a))if i not in inside]
    p={};values={}
    for b in range(1<<j):
        mask=sum(1<<inside[i]for i in bits(b))
        sign=(-1)**(j-b.bit_count())
        G=[(x,e*sign) for x,e in F.items() if x&X==mask]
        assert sum(v for x,v in G)==c
        vec=tuple(sum(v for x,v in G if x>>i&1)for i in outside)
        val=sum(a[i]for i in bits(mask))
        assert vec==values.setdefault(val,vec)
        assert sum(v*a[i]for v,i in zip(vec,outside))==c*(d-val)
        p[b]=vec
    rows=[]
    for ell in range(len(outside)):
        coef=[p[1<<i][ell]-p[0][ell]for i in range(j)]
        assert sum(b*b for b in coef)<=12*D**2
        assert all(p[x][ell]==p[0][ell]+sum(coef[i]for i in bits(x))for x in p)
        rows.append(coef)
    q=mat_rank(rows)
    assert 12*D**2*q>=j and 2**q<=len(set(p.values()))<=sum(a)+1

def fibers(m):
    for n in range(m+1):
        for a in combinations_with_replacement(range(1,5),n):
            families=defaultdict(list)
            for b in range(1<<n):families[sum(a[i]for i in bits(b))].append(b)
            for neg in range(1<<n):
                for d,T in families.items():
                    fiber(a,neg,d,{b:(-1)**((b&neg).bit_count()) for b in T})

def matching(E,left):
    if not left:yield 0,1;return
    i=min(left)
    for k,(a,b,w) in enumerate(E):
        if a!=i or b not in left:continue
        delta=(-1)**sum(i<x<b for x in left)
        for M,s in matching(E,left-{a,b}):yield M|1<<k,s*delta

def wt(E,M):return sum(E[i][2]for i in bits(M))
def pm(E,left):
    A=dict(matching(E,left))
    for M,s in A.items():
        assert s==(-1)**sum(a<c<b<d or c<a<d<b for (a,b,_),(c,d,_) in combinations([E[i]for i in bits(M)],2))
    return A

def primes():
    seen=[]
    for p in range(2,10000):
        if all(p%a for a in seen if a*a<=p):
            seen.append(p);yield p
def residual(E,F,D):
    V=set(bits(next(iter(F)))) # edge IDs of one residual matching
    support=set().union(*(set(bits(x))for x in F))
    graph=defaultdict(set)
    for e in support:
        i,j,_=E[e];graph[i].add(e);graph[j].add(e)
    assert all(len(t)<=2 for t in graph.values())
    fixed=0;cycles=[];h=len(F)
    while support:
        e=next(iter(support));C={e};Q=[e]
        for k in Q:
            i,j,_=E[k]
            for u in graph[i]|graph[j]:
                if u not in C:C.add(u);Q.append(u)
        support-=C
        if len(C)==1:fixed|=1<<e;continue
        assert len(C)%2==0
        U=sum(1<<i for i in C&V);R=sum(1<<i for i in C-V)
        if wt(E,U)>wt(E,R):U,R=R,U
        cycles.append((U,R,wt(E,R)-wt(E,U)))
    baseline=wt(E,fixed)+sum(wt(E,u)for u,v,a in cycles)
    cost=wt(E,next(iter(F)))
    allphases={}
    for p in range(1<<len(cycles)):
        M=fixed+sum(pair[p>>i&1] for i,pair in enumerate(cycles))
        assert (wt(E,M)==cost)==(M in F)
        if M in F:allphases[p]=F[M]
    assert len(allphases)==h
    j,dlt,*_=initial(allphases)
    assert dlt==D
    free=[i for i,(_,_,a)in enumerate(cycles)if not a]
    pos=[i for i,(_,_,a)in enumerate(cycles)if a]
    G={x:s for x,s in allphases.items() if not any(x>>i&1 for i in free)}
    assert len(G)*(1<<len(free))==h and initial(G)[1]<=dlt
    N=sum(a for _,_,a in cycles)
    assert N<=sum(abs(w)for a,b,w in E)
    S['free cycles']+=len(free)
    S['positive cycles']+=len(pos)
    for idx,p in enumerate(primes(),1):
        sec=lambda M:sum(pow(2,i,p)for i in bits(M))
        if not all(sec(cycles[i][0])!=sec(cycles[i][1])for i in free):continue
        if len({sec(sum(cycles[i][x>>i&1] for i in pos)) for x in G})!=len(G):continue
        score=[sec(M)for M in F]
        assert score.count(min(score))==1 and idx<=1+len(E)*(len(E)+len(G)**2)
        S['max prime index']=max(S['max prime index'],idx)
        break
    else:raise AssertionError('prime test exhausted')

def layer(E,n,F):
    S['layers']+=1
    left=set(range(n));initial_D=initial(F)[1]
    B=-(-initial_D.numerator//initial_D.denominator)
    D=initial_D;b=0
    while True:
        edges=defaultdict(set)
        freq=Counter(k for x in F for k in bits(x))
        for k in freq:
            u,v,_=E[k];edges[u].add(k);edges[v].add(k)
        A=next((a for a in sorted(edges) if len(edges[a])>=3),None)
        if A is None:break
        k=min(edges[A],key=lambda e:(freq[e],e))
        u,v,_=E[k]
        H={x^(1<<k):s for x,s in F.items() if x>>k&1}
        left-={u,v}
        cost=wt(E,next(iter(H)))
        J={x:s for x,s in pm(E,left).items() if wt(E,x)==cost}
        assert set(H)==set(J) and len({s*H[x]for x,s in J.items()})==1
        F=J;b+=1;D2=initial(F)[1]
        assert D2<=D*2/3
        D=D2
    assert 3**b<=2**b*B
    S['steps']+=b;S['max steps']=max(S['max steps'],b)
    residual(E,F,D)

def graphs():
    rng=Random(163)
    for n in (0,2,4,6,8,10):
        for _ in range(40):
            E=[(i,i+1,rng.randrange(-2,3))for i in range(0,n,2)]
            for i,j in combinations(range(n),2):
                if rng.randrange(10)<4:E.append((i,j,rng.randrange(-2,3)))
                if rng.randrange(30)==0:E.append((i,j,rng.randrange(-2,3)))
            rng.shuffle(E)
            G=defaultdict(dict)
            for x,s in pm(E,set(range(n))).items():G[wt(E,x)][x]=s
            for F in G.values():layer(E,n,F)

def cycles():
    for h in (4,6,8,10,12):
        for order in (list(range(h)),list(range(0,h,2))+list(range(1,h,2))):
            arr={x:k for k,x in enumerate(order)}
            E=[(*sorted((arr[i],arr[(i+1)%h])),0)for i in range(h)]
            F=pm(E,set(range(h)))
            print('cycle',h,'order',order,'signs',list(F.values()),'j and ratio',initial(F)[:2])
            layer(E,h,F)
if __name__=='__main__':
    cycles();graphs();print('graph phase',S,flush=True)
    fibers(6);print('all',S)

