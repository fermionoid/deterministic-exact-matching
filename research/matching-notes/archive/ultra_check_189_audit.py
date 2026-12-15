"""Independent verification of gap_clones, with and without propagation."""
from itertools import permutations,combinations
from collections import defaultdict

def graph(pi):
    m=len(pi);q=2*m
    assert sorted(pi)==list(range(1,m+1))
    def a(j):return q-2+j
    def d(j):return j-1
    A=[];B=[]
    for i in range(1,q+1):
        A.append((a(i),i%2))
        if i>1:A.append((d(i-1),1-i%2))
    for j,r in enumerate(pi,1):
        for i in (2*j,2*r-1):
            B.append((a(i),1-i%2))
            if i!=q:B.append((d(i),1-i%2))
    # position 0 is plus. Preserve parity and add two unmarked points at each seam.
    W=[]
    for part in (A,B):
        for e,s in part:
            if (1-len(W)%2)!=s:W.append(-1)
            W.append(e)
        W.extend([-1,-1])
    if len(W)%2:W.append(-1)
    for i in range(2*q-1):
        l,r=[j for j,x in enumerate(W) if x==i]
        assert (r-l)%2 and 1<r-l<len(W)-1
    return W

def key(W,s):
    if not s:return ()
    marked=[j for j,i in enumerate(W) if i>=0 and s>>i&1]
    odd=tuple((a,b) for a,b in zip(marked,marked[1:]+marked[:1]) if (a-b)%2==0)
    if len(odd) in (0,2):return odd

def subsets(m,k):
    for A in combinations(range(4*m-1),k):yield sum(1<<i for i in A)

def reps(W,g):
    d={}
    for s in g:
        K=key(W,s)
        if K is not None and (K not in d or s<d[K]):d[K]=s
    return d

def verify(pi):
    m=len(pi);q=2*m;W=graph(pi)
    full=((1<<q)-1)<<(q-1)
    assert {s for s in subsets(m,q) if key(W,s)==()}=={full}
    num=0
    for I in combinations(range(1,q+1),m):
        s=sum(1<<(q+i-2) for i in I);K=key(W,s)
        if K is None:continue
        active=[i for i in I if i<q and i+1 not in I]
        if K:
            ends={W[x] for ab in K for x in ab}
            active=[i for i in active if q+i-2 not in ends]
        for r in range(1<<len(active)):
            z=s
            for j,i in enumerate(active):
                if r>>j&1:z^=(1<<(q+i-2))|(1<<(i-1))
            assert key(W,z)==K and (not r or z<s)
            num+=1
    return num

def run(pi,detail=False):
    m=len(pi);W=graph(pi)
    full=((1<<(2*m))-1)<<(2*m-1)
    def main(S):return [x for x in S if x&full==x]
    R={0};stat=live=None;data=[]
    for k in range(1,2*m+1):
        V={x|1<<i for x in R for i in range(4*m-1) if not (x>>i&1)}
        r=reps(W,V);R=set(r.values())
        if k==m:
            f=reps(W,subsets(m,k));stat=len(main(set(f.values())));live=len(main(R))
            if detail:
                print("diff",[(key(W,x),x,f[key(W,x)]) for x in main(R) if x!=f[key(W,x)]][:5])
        data.append((k,len(R),len(main(R))))
    if detail:print(pi,"stat live",stat,live,data)
    return stat,live,full in R

if __name__=='__main__':
    for m in range(1,5):
        counts=defaultdict(int);num=0
        for pi in permutations(range(1,m+1)):
            num+=verify(pi)
            st,li,end=run(pi);typ=bool(st),bool(li),end
            if counts[typ]==0:run(pi,True)
            counts[typ]+=1
        print(m,num,dict(counts),flush=True)


def converse():
    W=[-1]*36
    for i in range(6):
        a=6*i+int(i in (1,2))
        W[a]=W[a+3]=i
    T=57
    def level(k):
        for c in combinations(range(6),k):yield sum(1<<i for i in c)
    assert {s for s in level(4) if key(W,s)==()}=={T}
    f=reps(W,level(2))
    assert f[()]==6 and all(s&~T for s in f.values())
    active={0};hist=[]
    for k in range(1,5):
        V={s|1<<i for s in active for i in range(6) if not s>>i&1}
        r=reps(W,V);active=set(r.values())
        hist.append(r[()])
    assert hist==[1,9,25,57]
    print('converse',f[()],hist)

if __name__=='__main__':converse()

def plus_gap(pi):
    m=len(pi);q=2*m
    W=graph(pi)
    T=((1<<q)-1)<<(q-1)
    A={0};counts=[]
    for j in range(1,q+1):
        C={s|1<<i for s in A for i in range(2*q-1) if not s>>i&1}
        R={}
        for s in sorted(C):
            z=key(W,s)
            if z is None:continue
            R.setdefault(z,s)
            if not z:
                B=[j for j,x in enumerate(W) if x>=0 and s>>x&1]
                for a,b in zip(B,B[1:]+B[:1]):R.setdefault((a,b),s)
        A=set(R.values());counts.append(sum(s&T==s for s in A))
        if not counts[-1]:break
    return counts

if __name__=='__main__':
    for m in range(1,5):
        misses=[(p,c) for p in permutations(range(1,m+1)) if (c:=plus_gap(p))[-1]==0]
        print('plus gap',m,len(misses),misses[:1],flush=True)

if __name__=='__main__':
    p=(6,8,7,2,1,5,4,3)
    seen=plus_gap(p)
    print('plus gap explicit',p,seen,flush=True)
    assert seen==[16,120,214,152,52,21,4,1,1,2,1,0]
