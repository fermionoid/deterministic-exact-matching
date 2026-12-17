"""Recompute triples by unordered subsets, and Pfaffians by expansion on the least label."""
from functools import lru_cache
from itertools import combinations,permutations
from collections import Counter
from math import gcd,isqrt
from ultra_check_135_signal import data,gg

def triangle(a):
    n=len(a)
    c=0;three=False
    for i,j,k in combinations(range(n),3):
        g=(j-i,k-j,i+n-k)
        if not all(d&1 for d in g):continue
        x,y,z=sorted((a[i],a[j],a[k]))
        if (y-x)%2 and (z-y)%2 and (x+n-z)%2:
            c+=g.count(1)
            three|=3 in g
    steps=[(a[(i+1)%n]-a[i])%n for i in range(n)]
    h=[(v if v%2==0 else v-n)//2 for v in steps]
    assert sum(h)%n==0
    deviation=sum(abs(x-sum(h)//n) for x in h)
    assert deviation<=4*c
    jvals=[j for j in range(2,n//2+1) if 2*j*abs(h[0])==n+(1 if j%2 else -1)]
    assert (c==0)==(len(set(steps))==1 and bool(jvals))
    assert c or three==(n>=7)
    return int(c==0),deviation,c

def pfaff(n,s):
    @lru_cache(None)
    def rec(mask):
        if mask==0:return 1
        h=mask&-mask
        i=h.bit_length()-1
        rest=mask^h
        ans=0
        for j,w in (((i+s)%n,1),((i-s)%n,-1)):
            if rest>>j&1:
                neg=(rest&((1<<j)-1)).bit_count()%2
                ans+=(-w if neg else w)*rec(rest^(1<<j))
        return ans
    return rec

def check_pf(n):
    m=n//2
    A=pfaff(n,1)
    cand=[(mask,A(mask)) for mask in range(1<<n) if mask.bit_count()%2==0 and A(mask)]
    count=0
    for s in range(1,n):
        if gcd(n,s)>1:continue
        B=pfaff(n,s)
        p,ex=data(n,s)
        H=[[0]*n for _ in range(m+1)]
        P=[0]*(m+1);hits=[0]*(m+1)
        pos=[(i*pow(s,-1,n))%n for i in range(n)]
        def inv(L):
            return (-1)**sum(x>y for i,x in enumerate(L) for y in L[i+1:])
        full=inv(pos)
        for mask,av in cand:
            val=av*B(mask)
            if not val:continue
            d=mask.bit_count()//2
            assert val==full*inv([pos[i] for i in range(n) if not mask>>i&1])
            P[d]+=val;hits[d]+=1
            if mask&1:continue
            for i in range(1,n):
                if not mask>>i&1:H[d][i]+=val
        assert P==p
        for i in range(1,n):
            assert ex(i)==[row[i] for row in H]
        g=gg(n,s)
        for d,x in enumerate(hits):
            assert bool(x)==(d%2==0 or d>=g)
            assert not x or P[d] or any(H[d])
        if n==17 and s==4:print('direct n,s,d,hits,P,excluded',n,s,7,hits[7],P[7],H[7][1:m+1])
        B.cache_clear()
        count+=m+1
    A.cache_clear()
    return count

if __name__=='__main__':
    assert all(1000003%d for d in range(2,isqrt(1000003)+1))
    for n in (5,7,9):
        c=Counter()
        for p in permutations(range(1,n)):
            z,l,t=triangle((0,)+p)
            c[z]+=1
        print('triple',n,c)
    print('direct layers',sum(check_pf(n) for n in range(3,22,2)))

