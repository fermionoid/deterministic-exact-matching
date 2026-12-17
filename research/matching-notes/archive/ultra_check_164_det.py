"""Check odd/even exponent issue and force-vs-retain with GF(4) coefficients.
Symbolic sparse polynomial arithmetic, no interpolation and no use of a PIT library."""
from itertools import combinations
from collections import Counter
from random import Random
from ultra_check_164_paths import bits,pm,expand,wt
r=Random(164000)
stats=Counter()
def mul(x,y):
    z=(x if y&1 else 0)^((x<<1)if y&2 else 0)
    return z^7 if z>=4 else z
def add(P,a,v):
    P[a]=P.get(a,0)^v
    if not P[a]:del P[a]
def det(E,n,c,v,allowed):
    entries=[[]for _ in range(n)]
    for e in allowed:
        a,b,w=E[e]
        for i,j in [(a,b),(b,a)]:
            entries[i].append((j,w+c,e+1,v[e]))
    D={0:{(0,0,0):1}}
    for row in entries:
        H={}
        for X,P in D.items():
            for j,z,k,alpha in row:
                if X>>j&1:continue
                U=H.setdefault(X|(1<<j),{})
                for (d,h,t),u in P.items():
                    add(U,(d+z,h,t),u)
                    add(U,(d+z,h+1,t+k),mul(alpha,u))
        D=H
    return D.get((1<<n)-1,{})

def verify(E,n):
    c=max([0]+[-w for a,b,w in E])
    v=[r.randrange(4)for e in E]
    allowed=set(range(len(E)))
    all_pm=pm(E,n)
    def checked(A):
        stats['determinants']+=1
        L=det(E,n,c,v,A)
        P={}
        for M in all_pm:
            if any(e not in A for e in bits(M)):continue
            fee=wt(E,M)+n//2*c
            for mask in expand([M]):
                z=1
                for e in bits(mask):z=mul(z,v[e])
                add(P,(fee,mask.bit_count(),sum(i+1 for i in bits(mask))),z)
        assert L=={tuple(2*a for a in key):mul(z,z)for key,z in P.items()}
        return L
    D=checked(allowed)
    if not D:return
    key=r.choice(sorted(D))
    used=0
    for i in reversed(range(len(E))):
        if i not in allowed:continue
        if checked(allowed-{i}).get(key,0):
            allowed.remove(i)
        else:
            used|=1<<i
            allowed={a for a in allowed if a==i or set(E[a][:2]).isdisjoint(E[i][:2])}
            assert checked(allowed).get(key,0)
    assert used in all_pm and 2*wt(E,used)+n*c==key[0]
    stats['recoveries']+=1
if __name__=='__main__':
    verify([],0)
    for n in (2,4,6,8):
        for _ in range(25):
            E=[(i,i+1,r.randint(-3,3))for i in range(0,n,2)]
            for i,j in combinations(range(n),2):
                if r.random()<.32:E.append((i,j,r.randint(-2,2)))
            r.shuffle(E)
            verify(E,n)
    print(stats)

