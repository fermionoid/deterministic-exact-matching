"""Independent verification of the four-defect schedule. No input files."""
from collections import Counter
from itertools import product, combinations
import four_defects as main

def cuts(seq):
    p=seq[0]
    if p: yield 1,p[0]
    for row in seq:
        yield from zip(row,row[1:])
    if p: yield p[-1],1
    for row in seq[1:]: yield row[-1],row[0]

def abstract(maxn=7):
    stat=Counter()
    for n in range(maxn+1):
        for gain in product((-1,0,1),repeat=n):
            if sum(gain):continue
            for k in range(n+1):
                for breaks in product((False,True),repeat=max(n-k-1,0)):
                    rows=[list(range(k))]
                    for i in range(k,n):
                        if i==k or breaks[i-k-1]:rows.append([])
                        rows[-1].append(i)
                    z=[0]*n
                    hi=0
                    length=0
                    backwards=0
                    for op in main.schedule(rows[0],rows[1:],gain):
                        length+=1
                        assert 1<=len(op)==len(set(op))<=2
                        backwards+=any(z[i] for i in op)
                        for i in op:z[i]=1-z[i]
                        assert sum(u*v for u,v in zip(z,gain))==0
                        vals=[[z[i] for i in row] for row in rows]
                        hi=max(hi,sum(a!=b for a,b in cuts(vals)))
                        assert hi<=4
                    assert all(z) and length<=n+n*n//4
                    stat["all"]+=1
                    stat["path"]+=bool(k)
                    stat["path_and_ring"]+=0<k<n
                    stat["four"]+=hi==4
                    stat["backwards"]+=backwards>0
                    stat["longest"]=max(stat["longest"],length)
    print("abstract",maxn,stat,flush=True)

def matchings(n):
    def gen(V,M):
        if not V:
            yield frozenset(M)
            return
        i,*tail=V
        yield from gen(tail,M)
        for j,v in enumerate(tail):
            yield from gen(tail[:j]+tail[j+1:],M+[(i,v)])
    return gen(list(range(n)),[])

def verts(M):return {v for e in M for v in e}

def verify(pairs,X,Y):
    x=verts(X)
    y=verts(Y)
    m=len(pairs)
    def profile(V):
        return [int(u in V)+int(v in V) for u,v in pairs]
    c0=profile(x)
    c1=profile(y)
    assert c0.count(1)<=2 and 1 not in c1
    rest=set(X^Y)
    components=[]
    isolated=0
    while rest:
        C={rest.pop()}
        changed=True
        while changed:
            new={e for e in rest if set(e)&verts(C)}
            changed=bool(new)
            C.update(new)
            rest-=new
        ends=len(verts(C)&(x^y))
        assert ends in (0,2)
        components.append((C,ends))
        isolated+=not ends
    n=len(components)-isolated
    assert n<=m
    M=set(X)
    steps=0
    high=0
    back=0
    for change in main.route(pairs,X,Y):
        steps+=1
        assert change and change<=X^Y
        typ=[]
        for C,e in components:
            if change&C:
                assert C<=change
                typ.append(e)
        assert typ in [[0],[2],[2,2]]
        before=verts(M)
        M.symmetric_difference_update(change)
        z=verts(M)
        assert len(z)==2*len(M)==2*len(X)
        assert X&Y<=M<=X|Y and x&y<=z<=x|y
        assert len(z^before)==sum(typ)<=4
        back+=bool((before^z)&(before^x))
        c=profile(z)
        assert all(min(a,b)<=u<=max(a,b) for a,b,u in zip(c0,c1,c))
        high=max(high,c.count(1))
        assert high<=4
    assert M==Y and steps<=isolated+n+n*n//4
    return high,back,steps

def physical(maxm=4):
    stat=Counter()
    for m in range(maxm+1):
        pairs=list(zip(range(0,2*m,2),range(1,2*m,2)))
        pool=[[] for _ in range(m+1)]
        for M in matchings(2*m):
            V=verts(M)
            o=sum((u in V)!=(v in V) for u,v in pairs)
            if o<=2:pool[len(M)].append((M,o))
        for row in pool:
            for Y,oy in row:
                if oy: continue
                for X,ox in row:
                    hi,back,length=verify(pairs,X,Y)
                    stat["all"]+=1
                    stat["O2"]+=ox==2
                    stat["four"]+=hi==4
                    stat["longest"]=max(stat["longest"],length)
    print("physical",maxm,stat,flush=True)

def search(maxm=5):
    stat=Counter()
    for m in range(maxm+1):
        P={d:[] for d in range(m+1)}
        for mask in range(1<<max(0,2*m-1)):
            if mask&(mask<<1):continue
            V=mask|(mask<<1)
            P[mask.bit_count()].append(frozenset(i for i in range(2*m) if V>>i&1))
        for W in matchings(2*m):
            if len(W)!=m:continue
            def score(V):return sum((i in V)!=(j in V) for i,j in W)
            for d,VV in P.items():
                ans=[V for V in VV if not score(V)]
                seed=main.seed(W,d)
                assert seed in VV and score(seed)<=2
                sol,_=main.search(W,d)
                assert (sol in ans) if ans else (sol is None)
                stat["all"]+=1
                stat["yes"]+=bool(ans)
    print("search",maxm,stat,flush=True)

if __name__=="__main__":
    physical()
    search()
    abstract()

