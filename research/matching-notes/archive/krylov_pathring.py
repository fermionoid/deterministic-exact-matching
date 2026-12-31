from krylov_ring import *
def close(n,A,all=False,extra=False):
    succ={i:(j-1)%n for i,j in A}
    pred={b:a for a,b in succ.items()}
    starts=sorted(set(range(n))-set(pred))
    ends=sorted(set(range(n))-set(succ))
    assert len(pred)==len(succ)==len(A)
    for perm in permutations(starts):
        q=dict(succ);p=[]
        for x in perm:
            while True:
                p.append(x)
                if x not in q:break
                x=q[x]
        if len(p)!=n:continue
        if all and (p[-1]-p[0])%n!=1:continue
        if not extra and any(x==(y+1)%n for x,y in zip(p,p[1:])):continue
        yield tuple(p)
def form(m,d,w,mode):
    n,A,W,S=candidate(m,d,w)
    if n%2 or n//2 in S:return
    holes=set(range(n))-set(i for i,j in A)
    choices=[v for v in holes]+[None]
    seen=set()
    for j,(u,v) in enumerate(A):
        for a in choices:
            if a is None:
                G=A[:j]+A[j+1:]
            else:
                G=A[:j]+[(u,(a+1)%n),(a,v)]+A[j+1:]
            if any(i==b for i,b in G):continue
            for p in close(n,G,mode==1,mode==2):
                q=tuple((b-p[0])%n for b in p)
                if q in seen:continue
                seen.add(q)
                U=profile(p)
                if n//2 in sizes(U):continue
                if not clear(U,n//2):continue
                yield p,U
def run(maxn,mode):
    st=Counter()
    import math
    for n in range(8,maxn+1,2):
        for m in range(max(5,n-6),n+1):
            for ii in __import__("itertools").combinations(range(m),n-m):
                w=tuple(1+int(i in ii) for i in range(m))
                if any(w>w[i:]+w[:i] for i in range(m)):continue
                for d in range(2,m):
                    if math.gcd(d,m)>1:continue
                    for p,U in form(m,d,w,mode):
                        A=[(i,b) for i,r in enumerate(U) for b in r[1:]]
                        st[n]+=1
                        if feasible(n,A,n//2):
                            print('found',n,m,d,w,p,A,n//2,sizes(U),flush=True)
                            feasible(n,A,n//2,True);return
        print(n,st,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
