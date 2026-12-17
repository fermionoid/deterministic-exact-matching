"""All singly ineffective edges, from deletion DP and a modular certificate."""
from collections import Counter
from itertools import product


def powers(m, v, k):
    q=(1<<(m+1))-1
    v%=q
    terms=[1<<i for i in range(m+1) if v>>i&1]
    assert 1<=len(terms)<=k<=m
    while len(terms)<k:
        z=terms.pop()
        terms.extend((z//2,z//2) if z>1 else (1<<m,1<<m))
    assert sum(terms)%q==v
    return terms


def instance(m,scale,small=False):
    q=(1<<(m+1))-1
    r=(0 if small else 2*m+2)*q+(m*scale)%q
    n=2*r
    P=[1<<i for i in range(m+1)]
    steps=[4]*3 if small else powers(m,-m,m)
    group=[j%q for j in range(n-m+1)]
    for t in steps:
        group.append((group[-1]+1+scale*(t-1))%q)
    assert group.pop()==0 and len(group)==n
    def flag(x,y,c):
        z=(group[y]-group[x]-c)*pow(scale,-1,q)%q
        if x<n-m:
            return 'H' if not z else 'X'
        t=(1+z)%q
        return 'H' if t in P else ('U' if t==0 else 'X')
    assert all(flag(j,j,0)==flag(j,(j+1)%n,1)=='H' for j in range(n))
    return q,r,group,flag


def small_dp():
    m,scale=3,8
    q,r,g,flag=instance(m,scale,True)
    n=2*r
    pairs=range(n)
    H=[]; old=set()
    for x in pairs:
        H.append([])
        for y,c in product(pairs,range(2)):
            if flag(x,y,c)=='H':
                H[-1].append((y,c))
                old.add((x,y,c))
    # Bit i denotes exact red count i, with columns already used as state.
    def extend(dp,arcs):
        nxt={}
        for used,val in dp.items():
            for y,c in arcs:
                t=1<<y
                if not used&t:
                    nxt[used|t]=nxt.get(used|t,0)|(val<<c)
        return nxt
    def run(omit=-1):
        dp={0:1}
        for x in pairs:
            if x!=omit:
                dp=extend(dp,H[x])
        return dp
    allmask=(1<<n)-1
    spectrum=run()[allmask]
    assert not spectrum>>r&1
    U=set()
    for x in pairs:
        near=run(x)
        for y,c in product(pairs,range(2)):
            if (x,y,c) in old:
                continue
            if not near.get(allmask^(1<<y),0)>>(r-c)&1:
                U.add((x,y,c))
    assert U=={e for e in product(pairs,pairs,range(2)) if flag(*e)=='U'}
    # Determine all feasible numbers of U edges directly.
    dp={0:1}
    for x in pairs:
        arcs=H[x]+[(v,c+(n+1)) for u,v,c in U if x==u]
        dp=extend(dp,arcs)
    use=[k for k in range(n+1) if dp[allmask]>>(r+(n+1)*k)&1]
    assert use==[m]
    print("n",n,"r",r,"H",len(old),"U",sorted(U),"all counts of U",use)


def grouped(m,scale):
    q,r,g,flag=instance(m,scale)
    n=2*r
    groups=Counter(g)
    assert min(groups.values())>=4*m+4
    if scale==3:
        blue={scale*(t-1)%q for t in [0]+[1<<i for i in range(m+1)]}
        assert blue.isdisjoint({(a+1)%q for a in blue})
    special=list(range(n-m,n))
    def complete(e,terms):
        P=[0]*q
        out=Counter()
        inc=Counter()
        total=r
        for a,delta,c in e+[(g[j],scale*(t-1)%q,0) for j,t in terms]:
            total+=delta-c
            out[a]+=1
            inc[(a+delta)%q]+=1
            for i in range(delta):
                P[(a+i)%q]+=1
        assert total%q==0
        red=[total//q-z for z in P]
        for i in range(q):
            same=groups[i]-out[i]-red[i]
            assert red[i]>=0 and same>=0
            assert same+red[i-1]+inc[i]==groups[i]
        assert sum(red)+sum(k[2] for k in e)==r
    # Same-class physical identities are interchangeable within each group.
    checked=0
    for x in list(range(q))+special:
        for b,c in product(range(q),range(2)):
            f=flag(x,b,c)
            if f!='X':
                continue
            delta=(b-g[x])%q
            d=(delta-c)*pow(scale,-1,q)%q
            vals=powers(m,-d-int(x in special),m-int(x in special))
            complete([(g[x],delta,c)],list(zip([j for j in special if j!=x],vals)))
            checked+=1
    complete([],[(j,0) for j in special])
    print("m",m,"scale",scale,"n",n,"r",r,"repair classes",checked)


if __name__=="__main__":
    small_dp()
    for k in (3,4,5,6):
        grouped(k,1)
        if k%2==0:
            grouped(k,3)

