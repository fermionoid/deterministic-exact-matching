from random import Random
from collections import Counter
def analyze(E,n):
    adj=[[(x,c,1<<(u*n+x) if c else 0) for u,x,c in E if u==i] for i in range(n+1)]
    spec=[[0]*(n+1) for _ in range(n+1)]
    def go(i,h,c,r,A):
        if i==n+1:
            spec[h][c]|=r or (1<<(n*(n+1)))
            return
        if h<0:go(i+1,i,c,r,A)
        for x,w,t in adj[i]:
            if A>>x&1:continue
            go(i+1,h,c+w,r|t,A|1<<x)
    go(0,-1,0,0,0)
    if not all(any(S) for S in spec):return
    for t in range(2,n):
        B=[i for i in range(n+1) if spec[i][t]]
        if not B:continue
        U=1<<(n*(n+1))
        for i in B:U|=spec[i][t]
        if all(any(a&~U for a in spec[i][:t]) and any(a&~U for a in spec[i][t+1:]) for i in B):
            return t,B,[(i,j) for i,j,c in E if c and not (U>>(i*n+j)&1)]
if __name__=='__main__':
    r=Random(20261215);a=100
    for n in range(3,10):
        print('n',n,flush=True)
        for z in range(60000):
            E=[(i,i,r.randrange(2)) for i in range(n)]
            for i in range(1,n+1):E.append((i,r.randrange(i),r.randrange(2)))
            extra=[(i,j) for i in range(n+1) for j in range(n) if not any(u==i and x==j for u,x,c in E)]
            E.extend((i,j,r.randrange(2)) for i,j in r.sample(extra,r.randint(2,min(len(extra),n+1))))
            w=analyze(E,n)
            if w and len(w[1])<a:
                print(n,z,sorted(E),w,flush=True)
                a=len(w[1])
                if a<=2:quit()
