"""Finite checks for the affine and moment claims, independent of main code."""
from ultra_check_185_verify import *
from itertools import permutations
def root(V,x,c,mod):
    u,v,b,g=V; n=len(u)
    h=0;s=[]
    for i,j in zip(u,v):
        h+=((x>>i)&1)-((x>>j)&1);s.append(h)
    assert h%mod==0
    d=(c-sum(s))*pow(n,-1,mod)%mod
    y=[None]*n;z=[None]*n
    for i in range(n):
        y[b[i]]=(1-(x>>u[i]&1)-d-s[i-1])%mod
        z[g[i]]=(d+s[i])%mod
    return y,z

def order(masks):
    s=set()
    for x in masks:
        w=x
        while True:
            s.symmetric_difference_update((w,))
            if not w:break
            w=(w-1)&x
    return min(w.bit_count() for w in s)
def degree(d,k):
    f=[int(i in d) for i in range(1<<k)]
    for j in range(k):
        for x in range(1<<k):
            if (x>>j)&1:f[x]^=f[x^(1<<j)]
    return max(x.bit_count() for x,b in enumerate(f) if b)

def test(E):
    n=len(E[0]);M=pm(E)
    P=[view(E,i) for i in range(3)]
    bip=all((x^y)&1 for x,y in E[-1]);k=n-(1 if bip else 2)
    covered=set()
    for i,(u,v,b,g) in enumerate(P):
        truth=Counter(pieces(m,n)[i] for m in M)
        for x in range(1<<n):
            w=[0]
            for j,h in zip(u,v):
                w.append(w[-1]+(x>>j&1));w.append(w[-1]-(x>>h&1))
            assert truth[x]==(int(not w[-1] and max(w)-min(w)<=1)*(1+(x==0)))
    for a,c in product(range(2),repeat=2):
        z=(a,(n-a-c)%2,c)
        images=[]
        for i,(u,v,b,g) in enumerate(P):
            L=set()
            for x in range(1<<n):
                if x.bit_count()%2!=z[i] or sum(x>>j&1 for j in u)%2!=z[i]:continue
                y,r=root(P[i],x,z[(i+2)%3],2)
                vals=(x,mask(y),mask(r))
                m=sum(t<<(n*((i+j)%3)) for j,t in enumerate(vals));L.add(m)
                hits=[0]*(2*n)
                for j,(p,q) in enumerate(sum(E,())):
                    if m>>j&1:hits[p]+=1;hits[q]+=1
                assert all(t%2 for t in hits) and hits.count(3)==m.bit_count()-n
                assert tuple(h%2 for h in sizes(m,n))==z
            assert len(L)==1<<k
            images.append(L)
        assert images[0]==images[1]==images[2]
        covered.update(m for m in images[0] if m.bit_count()==n)
    assert set(M)==covered
    count=0
    for a in range(n+1):
        for b in range(n-a+1):
            z=(a,b,n-a-b)
            layer=[m for m in M if sizes(m,n)==z]
            allnz=True
            for i in range(3):
                r=projection(P[i],*z[i:],*z[:i])
                allnz&=bool(r)
                assert {mask(x) for x,y,h in r if min(y+h)>=0}=={pieces(m,n)[i] for m in layer}
                for m in layer:
                    bits=pieces(m,n)
                    for q in [2,4,n+1]:
                        y,h=root(P[i],bits[i],z[(i+2)%3],q)
                        assert max(y+h)<=1 and (mask(y),mask(h))==(bits[(i+1)%3],bits[(i+2)%3])
            assert not allnz or layer   # checks K=3,5 and bipartite K=7 only
            if not layer: continue
            u,v,_,_=P[0]
            remove={u[0]} if bip else {next(j for j in range(n) if u.count(j)==1),next(j for j in range(n) if u.count(j)!=1)}
            for d in range(1,1<<len(layer)):
                vals=[m for j,m in enumerate(layer) if d>>j&1]
                j=order(vals)
                for i in range(3):assert j==order([pieces(m,n)[i] for m in vals])
                D={mask([m>>i&1 for i in range(n) if i not in remove]) for m in vals}
                assert len(D)==len(vals) and degree(D,k)==k-j
                count+=1
    return bip,count

if __name__=='__main__':
    for n in (3,5,7):
        stream=mk(n) if n<7 else (next(mk(n))[:2]+(tuple((2*i,2*j+1) for i,j in enumerate(p)),) for p in permutations(range(n)))
        totals=Counter()
        for E in stream:
            if any(view(E,i) is None for i in range(3)):continue
            b,c=test(E);totals[b]+=1;totals['nonzero weighted layers']+=c
        print(n,totals,flush=True)

