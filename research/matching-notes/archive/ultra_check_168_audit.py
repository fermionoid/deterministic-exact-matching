"""Finite checks of antichain rows and the two thresholds. No project imports."""
from collections import Counter
from itertools import combinations,product
from math import comb
from random import Random
rng=Random(168)
stats=Counter()

def init(q):
    global add,mul,neg,inv
    r=range(q)
    def times(a,b):
        if q!=4:return a*b%q
        y=(a if b&1 else 0)^((a<<1)if b&2 else 0)
        return y^7 if y>=4 else y
    add=[[x^y if q==4 else (x+y)%q for y in r]for x in r]
    mul=[[times(x,y)for y in r] for x in r]
    neg=[add[a].index(0) for a in r]
    inv=[0]+[mul[a].index(1)for a in range(1,q)]

def rank(rows):
    piv={}
    for a in rows:
        a=list(a)
        for i in range(len(a)):
            x=a[i]
            if not x:continue
            if i in piv:
                a=[add[t][neg[mul[x][u]]]for t,u in zip(a,piv[i])]
            else:
                piv[i]=[mul[inv[x]][t]for t in a];break
    return len(piv)

def validate(A,j):
    # rows x, arbitrary columns y in a fixed binary order
    assert len(A)==1<<j
    for col in zip(*A):
        C=[x for x,t in enumerate(col)if t]
        if any(x&y==x for x,y in combinations(C,2)):return
    S=[tuple(i for i,t in enumerate(row)if t) for row in A]
    H=list(map(len,S));h=sum(H)
    assert min(H)>0
    r=rank(A);d=len(set(S))
    stats['accepted']+=1;stats['max j']=max(stats['max j'],j)
    if r!=d:stats['rank vs support distinct']+=1
    if r>d:stats['rank larger']+=1
    for D in (r,d):
        assert D>=j+1
        for b in range((j+1)//2):
            for a in ((j-1)//2-b,j-1-2*b):
                U=sum(D*t>1<<a for t in H)
                assert U>=sum(comb(j,i)for i in range(b+1))
                if U==sum(comb(j,i)for i in range(b+1)):stats['tight threshold']+=1
        assert 9**j*4**j<=(12*D*h)**2*8**j
        assert 5**j*2**j<=8*D*h*4**j

def check(c,n,allsplits=True):
    stats['tested']+=1
    C=list(c)
    # upper subset transform of the physical coefficients
    for i in range(n):
        for a in range(1<<n):
            if not (a>>i&1):C[a]=add[C[a]][C[a|1<<i]]
    j=min(a.bit_count() for a,t in enumerate(C) if t)
    if j<1:return
    for I,t in enumerate(C):
        if t and I.bit_count()==j:
            def coords(J):
                L=[0]
                for i in range(n):
                    if J>>i&1:L+=[x|1<<i for x in L]
                return L
            X=coords(I);Y=coords(((1<<n)-1)^I)
            validate([[c[x|y]for y in Y]for x in X],j)
            if not allsplits:break

def exhaustive():
    for q,n in [(2,4),(3,3),(4,3)]:
        init(q)
        for c in product(range(q),repeat=1<<n):
            if any(c):check(c,n)
    print('exhaustive',stats,flush=True)
def more():
    for q in [2,3,4,5]:
        init(q)
        for n in range(4,10):
            for _ in range(24):
                w=[rng.randrange(1,5)for i in range(n)]
                target=sum(w[i]for i in range(n)if rng.randrange(2))
                arr=[rng.randrange(1,q) if sum(w[i]for i in range(n)if b>>i&1)==target else 0 for b in range(1<<n)]
                check(arr,n,False)
        # Whole layers with high first degree in positive characteristic.
        for n in (4,6,10,14):
            check([int(x.bit_count()==n//2)for x in range(1<<n)],n,False)
        # x determines its own complement block, plus an independent binary bit
        # with arbitrary nonzero row-dependent coefficients summing to a fixed sign.
        if q>=4:
            for j in range(1,6):
                A=[]
                for i in range(1<<j):
                    v=neg[1] if i.bit_count()%2 else 1
                    c=rng.choice([t for t in range(1,q)if t!=v])
                    row=[0]*(2<<j)
                    row[i]=c;row[(1<<j)+i]=add[v][neg[c]]
                    A.append(row)
                # The arbitrary split above need not preserve j:
                # actually calculate the order; never assume it.
                check([A[x%(1<<j)][x>>j]for x in range(2<<(2*j))],2*j+1,False)
    print('all',stats)
if __name__=='__main__':
    exhaustive();more()

