"""Small-instance comparison of physical-edge recursion and boundary/residue DP."""
from collections import Counter,defaultdict
from itertools import product
from random import Random

stats=Counter()

def insert(piv,v,data=0):
    while v:
        i=v&-v
        if i in piv:
            z,d=piv[i]
            v^=z
            data^=d
        else:
            piv[i]=(v,data)
            return None
    return data

def values(E,T,q):
    table={(0,0)}
    for x,y,w in E:
        table|={(v^(1<<x)^(1<<y),(z+w)%q) for v,z in table}
    return {z for v,z in table if v==T}

def verify(E,x,T,q,r):
    for i,(u,v,w) in enumerate(E):
        if x>>i&1:
            T^=(1<<u)^(1<<v)
            r-=w
    assert T==0 and r%q==0 and 0<=x<1<<len(E)

def recurse(E,T,p,q):
    stats['nodes']+=1
    inc={}
    C=[]
    for j,(a,b,w) in enumerate(E):
        x=insert(inc,(1<<a)^(1<<b),1<<j)
        if x is not None:
            C.append(x)
    off=insert(inc,T)
    if off is None:
        stats['impossible']+=1
        return {}
    if q==1:
        return {0:off}
    representative={}
    K=0
    W=[0]*len(E)
    for i,(a,b,w) in enumerate(E):
        v=sum(((z>>i)&1)<<j for j,z in enumerate(C))
        if not v:
            K+=w*((off>>i)&1)
            continue
        h=representative.setdefault(v,i)
        if (off>>h ^ off>>i)&1:
            K+=w
            W[h]-=w
            stats['complement']+=1
        else:
            W[h]+=w
    W=[w%q for w in W]
    J=[i for i,w in enumerate(W) if w%p]
    mask=sum(1<<i for i in J)
    piv={}
    for z in C:
        insert(piv,z&mask)
    assert len(J)<=3*len(piv)
    if not J: stats['no_units']+=1
    patterns=[off&mask]
    for z,_ in piv.values():
        patterns += [x^z for x in patterns]
    assert len(set(patterns))==1<<len(piv)
    idx=[i for i in range(len(E)) if not (mask>>i&1)]
    nextE=[(*E[i][:2],W[i]//p) for i in idx]
    answers={}
    for bits in patterns:
        fixed=K
        T1=T
        for i in J:
            if bits>>i&1:
                u,v,_=E[i]
                T1^=(1<<u)^(1<<v)
                fixed+=W[i]
        sub=recurse(nextE,T1,p,q//p)
        assert sub
        for z,x in sub.items():
            t=(fixed+p*z)%q
            sol=bits|sum(((x>>j)&1)<<i for j,i in enumerate(idx))
            verify(E,sol,T,q,t)
            answers[t]=sol
    return answers

def check(E,T,p,q):
    answers=recurse(E,T,p,q)
    truth=values(E,T,q)
    assert answers.keys()==truth,(E,T,p,q,answers,truth)
    stats['cases']+=1
    stats['residues']+=len(truth)
    stats['targets']+=q

if __name__=='__main__':
    pairs=[(0,1),(1,2),(2,0),(0,1),(0,0)]
    for vals in product([None,-1,1,3,8],repeat=len(pairs)):
        E=[(a,b,w) for (a,b),w in zip(pairs,vals) if w is not None]
        for T in (0,3,5,6):
            check(E,T,3,9)
    print('systematic',stats,flush=True)
    r=Random(148)
    for _ in range(550):
        n=r.randrange(1,9)
        p,q=r.choice([(3,3),(3,9),(3,27),(3,81),(5,25),(7,49),(11,11)])
        E=[(r.randrange(n),r.randrange(n),r.choice([0,1,-1,-p,p*p,2**317+1,-2**170-3,r.randint(-40,40)])) for _ in range(r.randrange(13))]
        T=0
        for a,b,_ in E:
            if r.getrandbits(1):T^=(1<<a)^(1<<b)
        if r.randrange(5)==0:T=r.randrange(1<<n)
        check(E,T,p,q)
    print('combined',stats)
