from pillow_path import *
def table(m):
    W=[set([0])]
    for i in range(1,m+1):W.append(W[i-1]|({x+(3<<(i-2)) for x in W[i-2]} if i>=2 else set()))
    return sorted((x+(1<<(m-1)) for x in W[-2]),key=int.bit_count)
@lru_cache(None)
def odd(m):
    T=table(m)
    return T,set(T)
def oddmin(B):
    A=sorted(B);m=len(B)
    if not m:return 999
    T,S=odd(m);r={x:i for i,x in enumerate(A)}
    w=[1<<r[b] for b in B]
    for x in T:
        if sum(w[i] for i in range(m) if x>>i&1) in S:return x.bit_count()
    return 999
def contract(B,t):return tuple(b for b in B if b not in t)
def trial(B):
    memo={};count=0;bad=[]
    def visit(C):
        if C in memo:return memo[C]
        g=oddmin(C);m=len(C)
        if g>=m-1:return g
        ys=[(visit(contract(C,t)),t) for t in pairs(sorted(C),C)]
        if min(ys,default=(999,()))[0]>g:bad.append((g,ys,C))
        memo[C]=g
        return g
    x=visit(B)
    return len(memo),bad
if __name__=='__main__':
    for n in range(7,49,2):
        out=[];cnt=0
        for s in range(1,n//2+1):
            if gcd(n,s)>1 or min(pow(s,-1,n),n-pow(s,-1,n))<s:continue
            a,b=trial(folded(n,s));cnt+=a
            if b:out.append((s,len(b),b[0]))
        print(n,cnt,out[:1],flush=True)
