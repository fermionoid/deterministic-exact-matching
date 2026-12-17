"""Independent checks of the upper-cost oracle and minimal feasible masks."""
from itertools import combinations
from collections import Counter,defaultdict
from random import Random
from functools import reduce
from operator import xor
from math import inf

freq = Counter()

def oracle(cols,r,y,k):
    """Return picked column indices, or None. Basis columns first."""
    def lowmask(m):
        return [j for j in range(r) if m >> j & 1]
    def complete(js):
        residual = reduce(xor,(cols[i] for i in js),y)
        return set(js)^set(lowmask(residual))
    assert cols[:r] == [1<<i for i in range(r)]
    if y.bit_count()<=k:
        freq['trivial']+=1
        return complete([])
    b=r-k
    for j,c in enumerate(cols):
        if (c&y).bit_count()>b:
            freq['large']+=1
            return complete([j])
    H=((1<<r)-1)^y
    rounds=0
    while True:
        hit=0
        selected=[]
        for i,c in enumerate(cols):
            rem=c&~H
            if rem.bit_count()<2 or rem&hit:
                continue
            hit |= rem
            selected.append(i)
            if len(selected)>=2*b*(1<<H.bit_count()):
                by=defaultdict(list)
                for j in selected:
                    by[cols[j]&H].append(j)
                freq['pack']+=1
                return complete(max(by.values(),key=len)[:2*b])
        if not hit:
            break
        H|=hit
        rounds+=1
        assert rounds<=b
    freq['DP',rounds]+=1
    groups=defaultdict(list)
    for i,c in enumerate(cols):
        out=c&~H
        assert out.bit_count()<2
        groups[out].append(i)
    costs={0:()}
    for out,js in groups.items():
        for j in js:
            for u,p in list(costs.items()):
                z = u^cols[j]
                if z not in costs or len(p)+1<len(costs[z]):
                    costs[z]=p+(j,)
        costs={u:p for u,p in costs.items() if (u^y)&out==0}
    return set(costs[y]) if y in costs and len(costs[y])<=k else None

def check(cols,r,queries=None):
    # Full minimum Hamming weights without any core.
    dist=[0]+[inf]*((1<<r)-1)
    for x in cols:
        dist=[min(d,dist[j^x]+1) for j,d in enumerate(dist)]
    if queries is None:
        queries=((y,k) for y in range(1<<r) for k in range(r+1))
    for y,k in queries:
        w=oracle(cols,r,y,k)
        assert (w is not None)==(dist[y]<=k)
        if w is not None:
            assert len(w)<=k and reduce(xor,(cols[i] for i in w),0)==y

def sys_check():
    for r in range(5):
        basis=[1<<j for j in range(r)]
        more=[x for x in range(1<<r) if x and x not in basis]
        for k in range(len(more)+1):
            for sub in combinations(more,k):
                check(basis+list(sub),r)
    check([1<<i for i in range(8)]+[3,12,48,192],8,[(255,6)])
    check([1<<i for i in range(10)]+[3,5,9,17,33,65,129,257,513,0,3],10,[(1023,8)])
    R=Random(7301)
    for _ in range(800):
        r=R.randrange(5,11)
        cols=[1<<i for i in range(r)]+[R.randrange(1<<r) for _ in range(R.randrange(22))]
        check(cols,r,[(R.randrange(1<<r),R.randrange(r+1)) for _ in range(6)])
    print(sum(freq.values()), 'upper-weight tests', freq)

def all_ker(n):
    spaces={frozenset([0])}
    for j in range(n):
        states=spaces.copy()
        for U in spaces:
            for v in range(1<<j,2<<j):
                states.add(U|frozenset(x^v for x in U))
        spaces=states
    return spaces

def minimal(n):
    # 1 is the only nonnegative solution in the translate 1+ker T.
    a=(1<<n)-1
    other=[]
    for U in all_ker(n):
        if a in U:
            continue
        q=n-len(U).bit_length()+1
        other.append((q,sum(1<<(a^v) for v in U if v)))
    count=Counter()
    examples={}
    for packed in range(1<<(n*n)):
        # Each row has n-1 off-diagonal bits and one offset.
        G=0
        for i in range(n):
            row=(packed>>(n*i))&a
            for s in range(1<<n):
                if s>>i&1 and (s&row).bit_count()%2:
                    G+=1<<(4*s)
        c=(G>>(4*a))*2
        if c>n:
            continue
        okmask=sum(1<<s for s in range(1<<n) if s.bit_count()>=2*((G>>(4*s))&15))
        for q,mask in other:
            if mask&okmask==0:
                assert n <= 4*(2*776*(q+2)+q+1)
                count[q]+=1
                examples.setdefault(q,([((packed>>(n*i))&a) for i in range(n)],mask))
    print('h',n,'terminal cases by rank',sorted(count.items()),'example',examples[min(count)])

if __name__=='__main__':
    sys_check()
    for n in range(1,5): minimal(n)
