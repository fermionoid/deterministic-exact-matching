"""Direct finite-field rank tests. Nonzero tests can certify YES, never NO."""
from collections import Counter
from itertools import islice
from random import Random
from balanced_index import system
from check_tour_coordinates import frames,physical
from tour_winding import perms

def field(binary):
    if not binary:
        p=1000000007
        return p,lambda x,y:(x-y)%p,lambda x,y:(x*y)%p,lambda x:pow(x,p-2,p)
    q=65536
    e=[1]
    for _ in range(q-2):
        z=2*e[-1]
        e.append(z^0x1100B if z>=q else z)
    assert len(set(e))==q-1 and 0 not in e
    log=[None]*q
    for i,x in enumerate(e):log[x]=i
    return q,lambda x,y:x^y,lambda x,y:e[(log[x]+log[y])%(q-1)] if x and y else 0,lambda x:e[-log[x]]
fields=[field(False),field(True)]

def ranks(S,seed):
    rng=Random(seed)
    n=S.n;b=S.b
    q,sub,mul,inv=fields[S.characteristic==2]
    param={1:1}
    def val(k):
        a=abs(k)
        if not a:return 0
        if a not in param:param[a]=rng.randrange(1,q)
        return param[a] if k>0 else sub(0,param[a])
    A=[(i,j,val(x)) for (i,j),x in S.A.items()]
    M=[[val(S.B.get((i,j),0)) for i in range(n)] for j in range(b)]
    basis={}
    def insert(c):
        for i in range(n):
            if c[i]==0:continue
            if i not in basis:
                h=inv(c[i])
                basis[i]=[mul(h,x) for x in c]
                return
            h=c[i]
            c=[sub(x,mul(h,y)) for x,y in zip(c,basis[i])]
    for j in range(S.T+1):
        for col in M:insert(col)
        yield len(basis)
        N=[[0]*n for _ in range(b)]
        for i,k,a in A:
            for x,y in zip(M,N):y[i]=sub(y[i],sub(0,mul(a,x[k])))
        M=N

def run():
    stats=Counter()
    for k in (3,5,7,9,11):
        D=tuple((2*i,2*i+1) for i in range(k))
        F=tuple((2*i+1,(2*i+2)%(2*k)) for i in range(k))
        samples=list(islice(frames(k),16 if k<9 else 0))
        samples.extend((D,F,tuple((2*i+1,2*j) for i,j in enumerate(p))) for p in islice(perms(k),6))
        for graph in samples:
            C={k-sum(x) for x,_,_ in physical(graph)}
            stats['graphs']+=1
            for r in range(1,k):
                for mode in ('three','binary','bip'):
                    try:S=system(*graph,r,mode)
                    except ValueError:
                        assert mode=='bip'
                        continue
                    if mode=='bip':
                        z=list(S.A.values())+list(S.B.values())
                        assert len(set(z))==len(z) and min(z)>1
                    if mode=='binary':
                        assert all(m==2 for v,m in Counter(map(abs,S.A.values())).items() if 1<v<=2*k+1)
                    target=(S.n-(r not in C),S.n)
                    for seed in range(6):
                        Q=tuple(ranks(S,3*k+seed))
                        assert Q[-2]<=target[0]
                        if Q[-2:]==target:break
                        stats['retry']+=1
                    assert Q[-2:]==target,(graph,r,mode,Q,target)
                    stats[mode,r in C]+=1
        print(k,stats,flush=True)

if __name__=='__main__':run()
