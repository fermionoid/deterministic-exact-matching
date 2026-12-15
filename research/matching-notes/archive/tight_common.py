from itertools import permutations,product
def data(a):
    n=len(a)
    ids=list(range(n))
    C=[(2*i+1,2*((i+1)%n)) for i in ids]
    D=[(a[i]^1,a[(i+1)%n]) for i in ids]
    return C+D

def cycles(E):
    n=len(E)//2; g=[[] for _ in E]
    for j,(x,y) in enumerate(E):
        g[x].append((y^1,j));g[y].append((x^1,j))
    def dfs(s,i,u,ed):
        if i//2<s//2:return
        if u>>(i//2)&1:
            if s==i:yield ed
            return
        for j,h in g[i]:
            yield from dfs(s,j,u|(1<<(i//2)),ed|(1<<h))
    return list(l for i in range(0,len(E),2) for l in dfs(i,i,0,0))
def packtest(C,n):
    m=(1<<n)-1; b=m<<n
    C=sorted(c for c in C if c!=m and c!=b)
    return not any((not x&y) and x+y!=m+b for i,x in enumerate(C) for y in C[:i])
def lp(C,n):
    import highspy as hs
    p=hs.Highs()
    p.silent()
    l=p.addVariable(name="l")
    a=[p.addVariable() for i in range(2*n)]
    p.addConstr(sum(a[:n])==1)
    p.addConstr(sum(a[n:])==1)
    for v in a:p.addConstr(v>=l)
    for c in C:p.addConstr(sum(v for i,v in enumerate(a) if c>>i&1)>=1)
    p.maximize(l)
    if p.getModelStatus()!=hs.HighsModelStatus.kOptimal:return -1,None
    return round(p.val(l),6),[round(p.val(v),4) for v in a]
def canon(a):
    n=len(a)
    for flip,turn in product([0,1],repeat=2):
        b=a[::-1] if turn else a
        for i,x in enumerate(b):
            if (x^turn^flip)&1:continue
            yield tuple(2*(((-1 if flip else 1)*(v//2-x//2))%n)+((v^turn^flip)&1) for v in b[i:]+b[:i])
def scan(n):
    from collections import Counter
    cnt=Counter();examples={};good=[]
    for pp in permutations(range(1,n)):
        for s in product([0,1],repeat=n-1):
            a=(0,)+tuple(2*v+b for v,b in zip(pp,s))
            E=data(a);C=cycles(E)
            if not packtest(C,n):continue
            if a!=min(canon(a)):continue
            o,v=lp(C,n)
            if o>0:good.append(a)
            num=sum(1 for u,w in zip(a,a[1:]+a[:1]) if (u^w)&1)
            h=sum(c.bit_count()<n for c in C) if hasattr(int,'bit_count') else sum(bin(c).count("1")<n for c in C)
            change=sum(((a.index(2*i) if 2*i in a else a.index(2*i+1))>=0) and ((2*i in a)!=(2*((i+1)%n) in a)) for i in range(n))
            sig=(int(o>0) if o>=0 else -1,change,num,h>0)
            cnt[sig]+=1
            if sig not in examples:examples[sig]=(a,o,v)
    print(n,len(good),cnt,flush=True)
    for sig,q in examples.items():
        if sig[0]>0:print(sig,q,flush=True)
    return good
if __name__=="__main__":
    import sys
    for x in sys.argv[1:]:scan(int(x))
