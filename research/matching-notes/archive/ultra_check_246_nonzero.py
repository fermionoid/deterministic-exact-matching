"""Test subdivided rings; exact matching enumeration for small n and physical edge verification at scale."""
from fractions import Fraction
from functools import lru_cache

def check(h):
    n=2*h+1
    N=3*n
    E=[(i,i,0,0) for i in range(n)]
    arc={}
    for i in range(n):
        for j in (0,1):
            a,b=(i,(i+1)%n)
            if j:a,b=b,a
            k=n+2*i+j
            g=int(i==j) if i<2 else 1 if i<=h else -1
            delta=-h if not i else 1-h if i==1 else 1
            E.append((k,k,int(g<0),max(0,-delta)))
            E.extend(((a,k,int(g>0),max(0,delta)),(k,b,0,0)))
            arc[i,j]=((a,k),(k,b))
    assert len(set((a,b)for a,b,w,c in E))==len(E)==7*n
    M={a:b for a,b,w,c in E if a==b}
    def value(used):
        m=dict(M)
        for a,b in used:m[a]=b
        assert sorted(m.values())==list(range(N))
        return tuple(sum(e[k]for e in E if m[e[0]]==e[1])for k in (2,3))
    def delta(used):
        return tuple(a-b for a,b in zip(value(used),value([])))
    assert value([])==(2*h,2*(2*h-1))
    for j in (0,1):
        assert delta([p for i in range(n)for p in arc[i,j]])==(0,0)
    for i in range(n):
        g,d=delta(arc[i,0]+arc[i,1])
        assert g==(1 if i<2 else 2 if i<=h else -2)
        assert d==(-2*h if i==0 else 2-2*h if i==1 else 2)
    W=Fraction(4*n,3)
    if h>=768:assert W>8*4**4 and 4*n>4*4**2
    cnt='-'
    if h<=5:
        # Branch by the least remaining degree across both shores.
        @lru_cache(None)
        def go(A,B):
            if not A:return {(0,0,0):1}
            opts={}
            for i in range(N):
                if A>>i&1:opts[i]=[]
                if B>>i&1:opts[N+i]=[]
            for e in E:
                a,b,w,c=e
                if a in opts and N+b in opts:
                    opts[a].append(e);opts[N+b].append(e)
            out={}
            for a,b,w,c in min(opts.values(),key=len):
                for (r,t,d),k in go(A^(1<<a),B^(1<<b)).items():
                    key=(r+w,t+c,d+2*(a!=b))
                    out[key]=out.get(key,0)+k
            return out
        best=value([])
        z=go((1<<N)-1,(1<<N)-1)
        cnt={(t,d):u for (r,t,d),u in z.items() if r==best[0] and t<=best[1]}
        assert cnt=={(best[1],0):1,(best[1],4*n):2}
    print('h,n,N,W,r,c,shortest diff,opt counts',h,n,N,W,*value([]),4*n,cnt)
for h in (2,3,4,5,768):check(h)

