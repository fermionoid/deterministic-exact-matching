"""Round 114. Integer matching enumeration and implementation checks."""
from collections import Counter
from itertools import combinations,product
from math import prod
from random import Random
from exp_flow import signed_moments,sidon_tags

def enumerate_pm(V,E):
    # Input as a list of identified edge instances; works on parallel edges.
    adj={i:[] for i in V}
    for idx,(i,j,*_) in enumerate(E):
        if i in adj and j in adj:
            adj[i].append((j,idx))
            adj[j].append((i,idx))
    def visit(S,M):
        if not S:
            crosses=sum((E[i][0]<E[j][0]<E[i][1]<E[j][1]) or
                        (E[j][0]<E[i][0]<E[j][1]<E[i][1]) for i,j in combinations(M,2))
            yield sum(E[k][2] for k in M),(-1)**crosses*prod(E[k][3] for k in M),tuple(E[k][4] for k in M)
            return
        u=min(S)
        for v,e in adj[u]:
            if v in S:yield from visit(S-{u,v},M+(e,))
    yield from visit(set(V),())

def reference(b,E,r,J):
    rows=[(s,sum(1<<a for a in A)) for c,s,A in enumerate_pm(range(b),E) if c==r]
    return tuple(sum(s*x**j for s,x in rows) for j in range(J+1))

def ring(b):
    return [(i,i+1,i%2) for i in range(b-1)]+[(0,b-1,1)]

def order_example():
    return ring(6)+[(0,2,0),(0,3,0),(1,3,1),(1,4,0)]

def generated(k,w=None):
    # Ring of 2k blocks, each with w-1 main positions and one buffer.
    if w is None:w=2*k+1
    p=2*k*w
    E=ring(2*p)
    for i in range(2*k):
        for j in (range(k,2*k) if i<k else [i-k]):
            x=2*(i*w+w-2)+1
            y=2*j*w
            E.append((min(x,y),max(x,y),0))
    assert len({e[:2] for e in E})==len(E)
    return 2*p,E,2*k*(w-2)

def jets():
    rng=Random(1431)
    ntests=0
    for b in [0,1,2,3,4,6,8,10]:
        for _ in range(32):
            E=[]
            for u,v in combinations(range(b),2):
                for i in range(rng.choice([0,0,0,1,1,1,2])):
                    E.append((u,v,rng.randrange(2),rng.choice([-13,-1,1,3]),len(E)))
            for r in range(-1,b//2+2):
                J=rng.randrange(6)
                assert signed_moments(b,E,r,J)==reference(b,E,r,J)
                ntests+=1
    for M in product([-1,0,1],repeat=6):
        E=[(u,v,M[i],(-1)**i*(i+1),i) for i,(u,v) in enumerate(combinations(range(4),2)) if M[i]!=-1]
        for r in range(3):
            assert signed_moments(4,E,r,5)==reference(4,E,r,5)
            ntests+=1
    huge=[(0,1,0,-(1<<500),2000),(0,1,0,1,2001),(0,1,1,-3,0)]
    for r in (0,1):assert signed_moments(2,huge,r,4)==reference(2,huge,r,4)
    print("jet checks",ntests+2)
    E=[(0,1,1,4,1),(2,3,0,1,2),(0,2,1,5,3),(1,3,0,1,4),(0,3,1,1,5),(1,2,0,1,6)]
    assert signed_moments(4,E,1,2)==(0,0,6480)
    E=sidon_tags(6,order_example())
    def trans(i):return 3-i if i in (1,2) else i
    E1=[(*sorted([trans(i),trans(j)]),c,a,b) for i,j,c,a,b in E]
    assert signed_moments(6,E,1,1)[0]==0 and signed_moments(6,E,1,1)[1]!=0
    assert signed_moments(6,E1,1,1)[0]==4
    for b in range(4,22,2):
        tags=sidon_tags(b,[(i,j,0) for i,j in combinations(range(b),2)])
        assert len(set(e[-1] for e in tags))==len(tags)
        assert [a for i,j,c,a,t in tags if j-i in (1,b-1)]==[1]*b
    try:signed_moments(2,[(0,1,0,1,2),(0,1,1,1,2)],1,1)
    except ValueError:pass
    else:raise AssertionError()

def family():
    from math import factorial
    for k in (2,3,4):
        b,G,r=generated(k)
        E=sidon_tags(b,G)
        target=[(s,set(P)) for c,s,P in enumerate_pm(range(b),E) if c==r]
        j=k*(k-1)//2
        assert len(target)==factorial(k)
        common=set.intersection(*(A for s,A in target))
        assert all(len(A-common)==k and abs(s)==2**(2*k) for s,A in target)
        p=1000000007
        for h in range(j+1):
            H=Counter()
            for s,A in target:
                for seq in product(A-common,repeat=h):H[sum(seq)]+=s
            if h<j:assert not any(H.values())
            else:assert sum(v*pow(2,z,p) for z,v in H.items())%p
        print("spanning cycle k,b,r,rows,order",k,b,r,len(target),j)

def machine_type():
    import numpy as np
    # Accepted by the current interface. The machine-integer shift overflows.
    for T in (int,np.int64):
        E=[(i,j,0,1,T(a)) for a,(i,j) in enumerate([(0,2),(1,3),(0,3),(1,2)],70)]
        print(T.__name__,signed_moments(4,E,0,1))
if __name__=="__main__":
    jets()
    family()
    machine_type()

