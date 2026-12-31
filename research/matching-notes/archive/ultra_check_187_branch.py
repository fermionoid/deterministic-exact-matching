"""Verify reachable subfamilies of the exact dependency graph, not a count upper bound."""
def cycles(p):
    K=len(p)
    assert sorted(p)==list(range(K))
    z=0
    for j in range(K):
        z=p[z]
        if not z:assert j==K-1

def instance(h):
    n=14*h+24; K=n+1
    starts=[3+6*j for j in range(h+1)]+[6*h+13,6*h+19,n-2]
    pi=[(i+2)%K for i in range(K)]
    for s in starts:
        x,y,z=[(s+i)%K for i in (0,2,4)]
        pi[x],pi[y],pi[z]=pi[y],pi[z],pi[x]
    cycles(pi);cycles([(i-1)%K for i in pi])
    assert all((j-i)%K in {2,4,K-2} for i,j in enumerate(pi))
    assert 3*(4*h+1)<K
    return pi

def parity(x):return x.bit_count()%2

def check(h,odd,high):
    pi=instance(h);K=len(pi);n=K-1
    cols=[0]*(2*n)
    for i,v in enumerate(pi[:-1]):
        for j in range(min(2*i+1,2*v),max(2*i+1,2*v)):
            cols[j]^=1<<i
    allbits=(1<<n)-1
    red,blue=allbits,0
    for j,H in enumerate(cols):
        if j%2:blue^=H
        else:red^=H
    assert red==blue==(1<<1 | 1<<(n-2) | 1<<(n-1))
    attached={v:1<<i for i,v in enumerate(pi[:-1])}
    def reduce(z,t,k,x):
        assert z<=t<=n and 0<k<=t and t-z==2*k+odd
        d={}
        def pivot(r):return 1<<(r.bit_length()-1) if high else r&-r
        for r,b in [(allbits,k%2),(red,(t-z)%2),(blue,(t-z)%2),(attached.get(z,0),0)]:
            while r:
                p=pivot(r)
                if p not in d:d[p]=(r,b);break
                a,c=d[p];r^=a;b^=c
            assert r or not b
        for p in sorted(d,reverse=high):
            if x&p:x^=d[p][0]
        return x
    def step(states,chord):
        (z,t,k),chars=states
        assert z<n and t>z
        if chord:
            assert pi[z]==z+2
            a,b,c=pi[z],t,k-1
        else:a,b,c=z+1,t+1,k
        H=cols[2*z+1] if chord else 0
        return (a,b,c),{reduce(a,b,c,x^H) for x in chars}
    def reach(states,pos):
        while states[0][0]<pos:states=step(states,False)
        assert states[0][0]==pos
        return states
    states=(0,4*h+odd,2*h),{0}
    for j in range(1,h+1):
        p=6*j+6
        states=reach(states,p)
        a=reach(step(states,True),p+4)
        b=step(reach(states,p+2),True)
        assert a[0]==b[0]
        states=a[0],a[1]|b[1]
        assert len(states[1])==1<<j
    (z,t,k),chars=states
    assert (z,t,k)==(6*h+10,8*h+10+odd,h)
    masks=[(1<<7)^(1<<(6*j+7)) for j in range(1,h+1)]
    assert len({tuple(parity(x&m) for m in masks) for x in chars})==1<<h
    if not odd:
        def witness(q):
            targets=[r+(r>=z) for r in range(n)]
            targets[q-2:q+1]=[q-1,q,q-2]
            for r,d in [(6*h+13,4),(6*h+19,4)]+[(6*h+24+2*j,2) for j in range(h-3)]:
                targets[r:r+d]=[r+d]+list(range(r+1,r+d))
            assert sorted(targets)==[j for j in range(K) if j!=z]
            assert all(v in (j,j+1,pi[j]) for j,v in enumerate(targets))
            X=sum(1<<j for j,v in enumerate(targets) if v==pi[j])
            assert X.bit_count()==k and sum(v!=j+1 for j,v in enumerate(targets))==t
            return X
        assert [witness(7)^witness(j*6+7) for j in range(1,h+1)]==masks
    return len(chars)

if __name__=='__main__':
    for h in (3,6,9,12):
        print('h,K, [YES low/high, NO low/high]',h,14*h+25,
              [check(h,b,p) for b in (0,1) for p in (False,True)],flush=True)

