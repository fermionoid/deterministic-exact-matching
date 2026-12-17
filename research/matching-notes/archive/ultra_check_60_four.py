"""Independent four-hole/minimum-move DP applied to candidate graphs."""
from itertools import combinations
from functools import lru_cache
from random import Random
from ultra_check_60_search import evaluate
def four(n,E,p):
    g=[{i^1} for i in range(2*n)]
    for u,v in E:g[u].add(v);g[v].add(u)
    @lru_cache(None)
    def best(w):
        if not w:return 0
        i=(w&-w).bit_length()-1
        return max([best(w^(1<<i)^(1<<j))+(p[i//2] if j==i^1 else 0) for j in g[i] if w>>j&1]+[-sum(p)-1])
    W=(1<<(2*n))-1
    ranks=[]
    for k in [2,4]:
        opt=[best(W-sum(1<<i for i in J)) for J in combinations(range(2*n),k)]
        ranks.append(sum(p)-min(x for x in opt if x>=0))
    return ranks
def sample(n,reps,bip):
    rng=Random(384+n)
    E={(2*i+1,(2*i+2)%(2*n)) for i in range(n)}
    E={tuple(sorted(e)) for e in E}
    free=[(u,v) for u in range(2*n) for v in range(u+1,2*n) if u^1!=v and (u,v) not in E and (not bip or (u^v)&1)]
    seen=0;best=1
    for it in range(reps):
        S=set(rng.sample(free,rng.randrange(n//2,n+n//2)))
        p=[1]*n if rng.random()<.6 else [rng.choice([0,1,1,1]) for i in range(n)]
        g,h,*_=evaluate(n,sorted(E|S),p)
        if g<=h:continue
        seen+=1
        a,b=four(n,E|S,p);assert a==h
        if g/max(a,b)>best:
            best=g/max(a,b)
            print(n,bip,it,best,g,a,b,sorted(S),p,flush=True)
    print('tested',n,bip,seen,best,flush=True)
if __name__=='__main__':
    for b in [True,False]:
        for n in [5,6,7,8]:sample(n,2000,b)

