"""Exhaustive supports for the trail construction on small multigraphs."""
from trail_degree import *
from random import Random

def rank_add(B,x):
    while x:
        b=x.bit_length()
        if b not in B:
            B[b]=x
            return True
        x^=B[b]
    return False

def verify_spans(seed=24546,rounds=210):
    rng=Random(seed)
    tests,matches,counts=0,0,0
    for k in range(rounds):
        n=rng.randrange(1,7)
        m=rng.randrange(0,10)
        E=[(rng.randrange(n),rng.randrange(n),rng.randrange(3)+(2**122 if k%11==0 else 0))
           for _ in range(m)]
        d=3 if k<20 and m<=6 else k%3
        T=rng.sample(range(n),2*rng.randrange(min(2,n//2)+1))
        if k%4==0:T=[]
        mask=sum(1<<v for v in T)
        universe=sorted((cost(E,x),x) for x in range(1<<m) if boundary(E,x)==mask)
        pool=set(candidates(n,E,T,d))
        assert pool<={s for w,s in universe}
        mons=[sum(1<<e for e in t) for i in range(d+1) for t in combinations(range(m),i)]
        B={}
        # Also check every prefix under the extra infinitesimal ordering.
        for w,s in universe:
            feature=sum(1<<i for i,q in enumerate(mons) if s&q==q)
            if rank_add(B,feature):assert s in pool
            matches+=1
        counts+=len(pool)
        tests+=1
    print("degree spans, number of graphs, feasible sets, distinct candidates",tests,matches,counts)

def verify_red(seed=27615,trials=180):
    rng=Random(seed)
    for k in range(trials):
        n=rng.randrange(1,8)
        red={i for i in range(n) if rng.randrange(2)}
        D=[(rng.randrange(n),rng.randrange(n)) for _ in range(rng.randrange(0,12))]
        E=[(i,j,int(i in red)+int(j in red)) for i,j in D]
        expected=min(((cost(E,x)//2,x) for x in range(1<<len(E))
                    if not boundary(E,x) and cost(E,x)%4==2),default=None)
        result=red_min(n,D,red)
        assert result==expected,(D,red,result,expected)
        # Complete the expansion, including loops and parallel base edges.
        edges=[(2*i,2*i+1,0) for i in range(len(E))]
        for v in range(n):
            ends=[2*i+s for i,pair in enumerate(D) for s in (0,1) if pair[s]==v]
            edges.extend((a,b,int(v in red)) for a,b in combinations(ends,2))
        kind,res=expansion(2*len(E),edges,list(range(len(E))))
        assert kind==("yes" if result else "no")
        if result: assert res[0]==result[0]
    print("odd expansion, graphs",trials)

if __name__=="__main__":
    verify_spans()
    verify_red()
    from ultra_check_06_projection import Instance
    for k in (7,30,34):
        G=Instance(k,k!=7)
        E=[(*ab,p) for ab,p in zip(G.edges,G.p)]
        typ,res=expansion(G.n,E,G.X)
        if k==7:assert typ=="no"
        else:assert typ=="yes" and res[0]==k//2
        print("review 06",G.n,typ,None if not res else (res[0],len(res[1])))
