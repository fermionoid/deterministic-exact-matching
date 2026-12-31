"""Independent exact oracle vs robust_integer.Instance on relaxed inputs."""
from itertools import combinations,product
from functools import lru_cache
from collections import Counter
from random import Random
from robust_integer import Instance, small_match, Obstruction


def possible(n, edges):
    # Bit shifts encode all integer red counts, no NetworkX.
    V = list(range(2*n))
    nbr = [[] for _ in V]
    for i,j,c in edges:
        nbr[i].append((j,c))
        nbr[j].append((i,c))

    @lru_cache(None)
    def f(S):
        if not S:
            return 1
        i = (S & -S).bit_length()-1
        rest = S ^ (1<<i)
        ans = 0
        for j,c in nbr[i]:
            if rest>>j&1:
                ans |= f(rest ^ (1<<j)) << c
        return ans
    return f((1<<(2*n))-1)


def judge(n,E,targets,L,K,limit=None):
    G=Instance(n,E)
    mask=possible(n,E)
    a=(mask&-mask).bit_length()-1
    b=mask.bit_length()-1
    for r in targets:
        status,out=G.solve(r,L,K,limit)
        assert status in ('YES','NO','UNKNOWN')
        true=r>=0 and bool(mask>>r&1)
        if status=='YES':
            assert true and len(out)==n and sorted(v for j in out for v in E[j][:2])==list(range(2*n))
            assert sum(E[j][2] for j in out)==r
        elif status=='NO':
            assert not true,(n,E,r,L,K,limit,status,out,mask)
        else:
            causes[out[0]]+=1
        counts[status]+=1
        if a<r<b:
            inside[status]+=1
        for k in ('forced','phase_queries','residue_queries','toward'):
            events[k]+=G.stats[k]
        events['restarts']+=max(0,len(G.trace)-1)


def small_cases():
    for colors in product(range(4),repeat=6):
        E=[(j,i,c) for (i,j),mask in zip(combinations(range(4),2),colors)
           for c in (0,1) if mask>>c&1]
        judge(2,E,[0,1,2],1,2)


def random_cases(rng):
    for n in range(3,10):
        for j in range(80):
            E=[]
            for u,v in combinations(range(2*n),2):
                if rng.randrange(10)<(j%7+1):
                    c=(u^v)&1 if j%3==0 else rng.randrange(2)
                    E.append((u,v,c))
                    if j%5==0:E.append((v,u,c))
                    if j%7==0:E.append((v,u,1-c))
            if j%2==0:
                E.extend((2*i,2*i+1,rng.randrange(2)) for i in range(n))
            rng.shuffle(E)
            L=1+j%4
            K=(10**40 if j==33 else L+1+j%5)
            judge(n,E,range(1,n),L,K,1 if j%11==0 else None)


def parity():
    # A matrix of anomalies, some of which are parallel and some reversed.
    # All these are intentionally outside the enormous degree hypothesis.
    for n in (12,16,20):
        for anomaly in range(5):
            E=[(u,v,int((u<n)!=(v<n))) for u,v in combinations(range(2*n),2)]
            if anomaly==1:E.append((1,0,1))
            if anomaly==2:E.append((n,0,0))
            if anomaly==3:E[0]=(1,0,1)
            if anomaly==4:E=[(u,v,c) for u,v,c in E if u!=0 or v<3]
            G=Instance(n,E)
            for limit in (1,2,None):
                for r in (n//2-1,n//2+1):
                    status,ans=G.solve(r,1,2,limit)
                    events['modcase '+status]+=1
                    if status=='YES':
                        assert G.verify(ans) and G.weight(ans)==r
                    if status=='NO':
                        assert anomaly in (0,4)
                    if anomaly in (0,4):
                        assert status!='YES'
                    if status=='UNKNOWN':
                        causes[ans[0]]+=1
                    else:
                        events['mod restarts']+=max(0,len(G.trace)-1)


def exterior(rng):
    for j in range(100):
        E=[(*rng.sample(range(8),2),0) for i in range(2+j%5)]
        d=2+j%5
        z={i:rng.randint(-2*d,2*d) for i in range(len(E))}
        ok=set()
        for sel in product((0,1),repeat=len(E)):
            ids=[e for e,v in enumerate(sel) if v]
            if len({v for e in ids for v in E[e][:2]})==2*len(ids):
                ok.add(sum(z[e] for e in ids)%d)
        for t in range(d):
            witness=small_match(E,z,t,d)
            assert (witness is not None)==(t in ok)
            if witness is not None:
                assert sum(z[e] for e in witness)%d==t
                assert len({v for e in witness for v in E[e][:2]})==2*len(witness)
            events['wedge']+=1


if __name__=='__main__':
    counts=Counter()
    inside=Counter()
    events=Counter()
    causes=Counter()
    rng=Random(250)
    small_cases()
    random_cases(rng)
    parity()
    exterior(rng)
    print(counts,inside,events,causes)

