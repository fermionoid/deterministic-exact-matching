"""Check the local combinatorial claims on unused and paired endpoints."""
from itertools import combinations
from functools import lru_cache
from collections import Counter
from random import Random


def each(mask):
    while mask:
        q=mask&-mask
        yield q.bit_length()-1
        mask-=q


def conn(neighbor,live):
    x=live&-live
    seen=x
    while x:
        q=x&-x
        x-=q
        more=neighbor[q.bit_length()-1]&live&~seen
        x|=more
        seen|=more
    return seen==live


def test(n,edges,stats,subsets=None):
    full=(1<<n)-1
    nbr=[0]*n
    for i,j in edges:
        nbr[i]|=1<<j
        nbr[j]|=1<<i
    if not conn(nbr,full):return
    @lru_cache(None)
    def possible(live):
        if not live:return True
        i=(live&-live).bit_length()-1
        return any(possible(live^(1<<i)^(1<<j)) for j in each(nbr[i]&live))
    if not possible(full):return
    stats['J']+=1
    R=[0]*n
    for i,j in combinations(range(n),2):
        if possible(full^(1<<i)^(1<<j)):
            R[i]|=1<<j
            R[j]|=1<<i
    if subsets is None:subsets=range(1,full+1)
    for T in subsets:
        if all(r&T for r in R):
            stats['T']+=1
            assert conn(R,T),(n,edges,T,R)


def ports():
    # Abstract last step of 6.3. Every branch touches >=3 actual
    # endpoints. No pair of independent edges from distinct branches.
    for n,m in [(2,2),(2,3),(3,3)]:
        E=list((i,j) for i in range(n) for j in range(m))
        def conflict(a,b):return a[0]==b[0] or a[1]==b[1]
        G=[]
        for mask in range(1,1<<len(E)):
            F=[E[t] for t in each(mask)]
            rows,cols=map(set,zip(*F))
            if len(rows)+len(cols)>=3:G.append((F,len(rows),len(cols)))
        count=[0,0,0]
        for K,rr,cc in G:
            if min(rr,cc)<2:continue
            count[0]+=1
            assert any(not conflict(a,b) for a,b in combinations(K,2))
            blocked={e for e in E if all(conflict(e,k) for k in K)}
            if len(blocked)<2:continue
            for I,ri,ci in G:
                if ri<2 or not blocked.issuperset(I):continue
                count[1]+=1
                for J,rj,cj in G:
                    if cj<2 or not blocked.issuperset(J):continue
                    count[2]+=1
                    assert any(not conflict(a,b) for a in I for b in J)
        print('ports',n,m,count)


def run():
    for n in [2,4,6]:
        stats=Counter()
        E=list(combinations(range(n),2))
        for mask in range(1<<len(E)):
            test(n,[E[i] for i in each(mask)],stats)
        print('all',n,dict(stats),flush=True)
    gen=Random(771912)
    for n in [8,10,12,14]:
        stats=Counter()
        for k in range(600):
            E=set((i,i+1) for i in range(0,n,2))
            prob=gen.choice([.10,.20,.25,.40,.70])
            E.update(e for e in combinations(range(n),2) if gen.random()<prob)
            T=[gen.randrange(1,1<<n) for _ in range(80)]
            test(n,E,stats,T)
        print('sample',n,dict(stats),flush=True)
    ports()


if __name__=='__main__':run()
