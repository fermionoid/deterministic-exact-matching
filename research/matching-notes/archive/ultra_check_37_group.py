"""Independent DP for Z/3 x Z/4, arbitrary perfect matchings on link endpoints plus outsiders.
No use of either supplied program. The test oracle lists every perfect matching of the full graph.
"""
from itertools import product
from functools import lru_cache
from collections import Counter,defaultdict
import random

def plus(a,b):return ((a[0]+b[0])%3,(a[1]+b[1])%4)
def neg(a):return ((-a[0])%3,(-a[1])%4)
def total(E,ids):
    x=(0,0);c=0
    for i in ids:
        c+=E[i][2];x=plus(x,E[i][3])
    return c,x,tuple(ids)
def retain(S,item):
    # sorted by cost, with edge IDs only for deterministic tie handling
    for j,r in enumerate(S):
        if r[1]==item[1]:
            if (item[0],item[2])<(r[0],r[2]):S[j]=item
            break
    else:S.append(item)
    S.sort(key=lambda r:(r[0],r[2]))
    del S[2:]
def combine(S,*lists):
    for choices in product(*lists):
        w,x,M=0,(0,0),()
        for cost,y,ids in choices:
            w+=cost;x=plus(x,y);M+=ids
        retain(S,(w,x,M))

def brute(n,E):
    incident=[[] for v in range(n)]
    for i,(a,b,*_) in enumerate(E):
        incident[a].append((b,i));incident[b].append((a,i))
    def go(U):
        if not U:
            yield ()
            return
        a=min(U)
        for b,i in incident[a]:
            if b in U:
                for L in go(U-{a,b}):yield (i,)+L
    return [total(E,L) for L in go(set(range(n)))]

def submasks(S):
    T=S
    while T:
        if T.bit_count()%2==0:yield T
        T=(T-1)&S
    yield 0

def dp(d,h,E):
    # d=cycle size, outside vertices are d .. d+h-1.
    pair=defaultdict(list)
    for i,(a,b,*_) in enumerate(E):
        retain(pair[min(a,b),max(a,b)],total(E,(i,)))
    empty=[(0,(0,0),())]
    @lru_cache(None)
    def local(L):
        if not L:return empty
        a=L[0];ans=[]
        for i,b in enumerate(L[1:],1):
            if pair[a,b]:combine(ans,pair[a,b],local(L[1:i]+L[i+1:]))
        return ans
    full=(1<<h)-1
    @lru_cache(None)
    def link(x,y,S):
        return local((min(x,y),max(x,y))+tuple(d+i for i in range(h) if S>>i&1))
    D={}
    def row(start,k):return D[start%d,k]
    for a in range(d):D[a,1]={(a,0):empty}
    for k in range(3,d,2):
        for a in range(d):
            R=defaultdict(list)
            for shift in [0,2]:
                u=(a+k-2)%d if shift==0 else a
                F=link(u,(u+1)%d,0)
                for state,c in row(a+shift,k-2).items():
                    if F:combine(R[state],c,F)
            for i in range(1,k-1,2):
                for j in range(1,k-i,2):
                    A,B,C=row(a,i),row(a+i,j),row(a+i+j,k-i-j)
                    for ((x,U),P),((y,V),Q),((z,W),T) in product(A.items(),B.items(),C.items()):
                        if U&V or U&W or V&W:continue
                        S=U|V|W
                        for F in submasks(full^S):
                            L=link(x,z,F)
                            if L:combine(R[y,S|F],P,Q,T,L)
            D[a,k]=dict(R)
    answer=[]
    for a in range(d):
        for k in range(1,d,2):
            for ((x,U),P),((y,V),Q) in product(row(a,k).items(),row(a+k,d-k).items()):
                if U&V:continue
                combine(answer,P,Q,link(x,y,full^U^V))
    return answer

def make(d,h,mode,R):
    def tag():return R.randrange(3),R.randrange(4)
    N=d+h
    V=[R.randint(-13,13) for _ in range(N)]
    slope=R.randint(-10,10)
    E=[]
    def edge(i,j,c,t):
        E.append((i,j,c+V[i]+V[j]+(slope if i%2==0 else -slope)*(i%2==j%2),t))
    for i in range(d):edge(i,(i+1)%d,0,(0,0) if not i else tag())
    p=total(E,range(0,d,2))[1];q=total(E,range(1,d,2))[1]
    E[0]=(*E[0][:3],plus(q,neg(p)))
    for i in range(d,N,2):edge(i,i+1,0,tag())
    if mode=='outside':
        edge(d,d+1,0 if R.randrange(2) else 3,plus(E[d][3],(1,1)))
    if mode=='path':
        edge(0,d,1,tag())
        edge(1,d+1,0,plus((1,1),plus(plus(E[0][3],E[d][3]),neg(E[-1][3]))))
    if mode=='random':
        for _ in range(2*N):
            x,y=R.sample(range(N),2)
            edge(x,y,R.choice([0,0,1,2,9]),tag())
    return E

def compare_local_sets():
    E=[(i,(i+1)%6,0,(0,0)) for i in range(6)]+[(6,7,0,(0,0)),(0,3,1,(1,0)),(1,6,9,(0,0)),(2,7,9,(0,0))]
    A=brute(8,E)
    restricted=[e for e in E if set(e[:2])<={0,3,6,7}]
    assert len(restricted)==2
    assert {frozenset(e[:2]) for e in restricted}=={frozenset({0,3}),frozenset({6,7})}
    assert min(w for w,g,L in A if g!=(0,0))==1
    assert all(any(j in L for w,g,L in A) for j in range(len(E)))
    assert min(w for w,g,L in dp(6,2,E) if g!=(0,0))==1
    print('local matching, no spanning odd path',restricted)
def main():
    compare_local_sets()
    R=random.Random(379)
    seen=Counter()
    for d in (2,4,6,8):
        for h in (0,2,4,6):
            for j in range(12):
                mode='random' if j>=3 else ('none' if not h or j==0 else ('path' if j==1 else 'outside'))
                E=make(d,h,mode,R)
                X=tuple(range(0,d,2))+tuple(range(d,d+h//2))
                Z=tuple(range(1,d,2))+tuple(range(d,d+h//2))
                base,g,_=total(E,X)
                assert total(E,Z)[:2]==(base,g)
                allvals=brute(d+h,E)
                assert min(w for w,_,_ in allvals)==base
                ans=dp(d,h,E)
                for w,x,L in ans:
                    assert total(E,L)==(w,x,L)
                    assert sorted(v for i in L for v in E[i][:2])==list(range(d+h))
                for banned in product(range(3),range(4)):
                    best=min((w for w,x,_ in allvals if x!=banned),default=None)
                    got=min((w for w,x,_ in ans if x!=banned),default=None)
                    assert got==best,(d,h,E,allvals,ans,banned)
                    seen['forbidden labels']+=1
                seen[mode]+=1
                by_cost=min((w-base for w,x,_ in allvals if x!=g),default=-1)
                seen['no' if by_cost<0 else 'tie' if by_cost==0 else 'expensive']+=1
    print(dict(seen))

if __name__=='__main__':main()
