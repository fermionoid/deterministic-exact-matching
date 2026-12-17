"""Enumerate all PMs. Check integer affine membership directly with integer row operations.
External vertices are d,d+1,...,d+h-1. The designated F is paired consecutively.
"""
from itertools import combinations,product
from functools import lru_cache
from collections import Counter
import random

def gcd(a,b):
    p,q,r,s=1,0,0,1
    while b:
        k=a//b;a,b=b,a-k*b
        p,q,r,s=r,s,p-k*r,q-k*s
    if a<0:return -a,-p,-q
    return a,p,q

def ax(a,u,b,v):
    return tuple(a*x+b*y for x,y in zip(u,v))

def insert(B,z,write=True):
    # The operations on a pivot row and a trial row have determinant one.
    changed=False
    for i in range(len(z)):
        if not z[i]:continue
        if i not in B:
            if write:B[i]=z if z[i]>0 else tuple(-a for a in z)
            return True
        u=B[i];a,b=u[i],z[i]
        if b%a==0:z=ax(1,z,-(b//a),u)
        else:
            if not write:return True
            g,x,y=gcd(a,b)
            B[i],z=ax(x,u,y,z),ax(-b//g,u,a//g,z)
            changed=True
    return changed

def matchings(N,E):
    H=[[] for _ in range(N)]
    for i,(a,b) in enumerate(E):
        H[a].append((i,b));H[b].append((i,a))
    def go(S):
        if not S:
            yield frozenset()
            return
        u=min(S)
        for j,v in H[u]:
            if v in S:
                for M in go(S-{u,v}):yield M|{j}
    return tuple(go(set(range(N))))

def skeleton(d,h,E,M):
    to={}
    for i in M:
        if i<d:continue
        a,b=E[i]
        to[a]=b;to[b]=a
    result=[]
    for i in range(d):
        if i not in to:continue
        v=to[i]
        while v>=d:v=to[d+((v-d)^1)]
        if i<v:result.append((i,v))
    return result

def tree(T):
    if not T:return True
    H=[set() for _ in T]
    for i,(a,b) in enumerate(T):
        for j,(c,d) in enumerate(T):
            if (a<c<b)!=(a<d<b):H[i].add(j)
    if sum(map(len,H))!=2*len(T)-2:return False
    S={0}
    for _ in T:
        S|=set().union(*(H[i] for i in S))
    return len(S)==len(T)

def setup(d,h,extra):
    E=[(i,(i+1)%d) for i in range(d)]+[(j,j+1) for j in range(d,d+h,2)]+extra
    P=matchings(d+h,E)
    F=frozenset(range(d,d+h//2))
    X,Z=[P.index(F|set(range(i,d,2))) for i in range(2)]
    T=[skeleton(d,h,E,A) for A in P]
    direct=[i for i,t in enumerate(T) if tree(t)]
    missing=[i for i,t in enumerate(T) if not tree(t)]
    rows=[tuple(int(j in A) for j in range(len(E)))+(1,) for A in P]
    endpoints=[{a for e in t for a in e} for t in T if t]
    @lru_cache(4096)
    def span(gens):
        B={}
        for i in gens:insert(B,rows[i])
        return B
    def trial(cost):
        C=[sum(cost[j] for j in A) for A in P]
        low,high=sorted((X,Z),key=C.__getitem__)
        ordinary=C[low]==min(C)
        second=ordinary and all(i==low or v>=C[high] for i,v in enumerate(C))
        clean=set(range(d))
        for i in [X,Z]:
            for j in P[i]-F:
                if any(j in A and c<C[i] for A,c in zip(P,C)):
                    clean.difference_update(E[j])
        good=all(clean.intersection(A) for A in endpoints)
        assert not second or good
        failures=[]
        for i in missing:
            B=span(tuple(j for j in direct if C[j]<=C[i]))
            if insert(B,rows[i],False):failures.append(i)
        if good and failures:raise AssertionError((E,cost,clean,P,X,Z,failures))
        return (ordinary,second,len(clean)==d,good,bool(failures))
    return E,P,trial

def add(stats,out):
    low,second,both,good,fail=out
    stats['trials']+=1
    stats['first_min']+=low
    stats['first_second']+=second
    stats['each_edge']+=both
    stats['good']+=good
    stats['good_neither_min']+=good and not low
    stats['gaps']+=fail
    stats['gaps_first_min']+=low and fail
    stats['gaps_good']+=good and fail

def main():
    B={}
    for z,delta in [((0,2,1),True),((2,0,1),True),((1,1,1),True),((3,-1,1),False)]:
        assert insert(B,z)==delta
    extras=[(i,j) for i,j in combinations(range(6),2) if j-i not in (1,5)]
    E,P,trial=setup(6,0,extras)
    assert len(P)==15
    stats=Counter()
    for C in product((0,1),repeat=len(E)):add(stats,trial(C))
    print('all K6 binary costs',dict(stats),flush=True)
    E,P,trial=setup(6,0,[(0,3),(1,4),(2,5)])
    stats=Counter()
    for C in product((-1,0,1),repeat=len(E)):add(stats,trial(C))
    assert trial([0,10]*3+[1,1,1])==(True,False,False,False,True)
    # Despite equality with the all-chord matching there is a cheaper singleton.
    assert trial([0,1]*3+[1,2,0])[:2]==(True,False)
    print('all K33 ternary costs',dict(stats),flush=True)
    for kind,d,extra,cost in [
        ('bad-edge-but-clean',6,[(0,3)],[0,5]*3+[1]),
        ('both-not-optimal',4,[(0,2),(1,3)],[0,1]*2+[-1,-1]),
        ('two-independent-groups',8,[(0,2),(1,3),(4,6),(5,7)],[0,5]*4+[1]*4)]:
        E,P,trial=setup(d,0,extra)
        print(kind,trial(cost),sorted(sum(cost[j] for j in A) for A in P))
    E,P,trial=setup(8,0,[(0,2),(1,3),(4,6),(5,7)])
    C=[1,0]*4+[0,1,1,2]
    print('one exception',trial(C),sorted((sum(C[j] for j in A),sorted(A)) for A in P))
    assert trial(C)==(True,False,False,False,True)
    C=[1,0]*4+[1,1,1,2]
    print('at second',trial(C),sorted((sum(C[j] for j in A),sorted(A)) for A in P))
    assert trial(C)==(True,True,True,True,False)
    R=random.Random(381)
    for h in (0,2,4,6):
        stats=Counter()
        for rep in range(45):
            d=R.choice((4,6,8))
            E,P,trial=setup(d,h,[tuple(R.sample(range(d+h),2)) for _ in range(d+h+3)])
            for j in range(16):
                C=[R.randint(-2,3) for i in E]
                if j%2:C[:d]=[-3,-2]*(d//2)
                if j%4==3:C[d:d+h//2]=[-2]*(h//2)
                add(stats,trial(C))
        print('random outside',h,dict(stats),flush=True)
if __name__=='__main__':main()
