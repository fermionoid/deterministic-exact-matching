"""Exact finite obstruction search on 3 pairs for the all-hidden variant."""
from itertools import product
from math import gcd
from collections import Counter

def edge(i,x,y):return 1<<(4*(i%3)+2*x+y)
def triangle(i,x,y,z):return edge(i,x,y)|edge(i+1,y,z)|edge(i+2,z,x)
F=[[edge(i,0,x)|edge(i,1,1-x) for x in range(2)] for i in range(3)]
T=[triangle(0,*v) for v in product(range(2),repeat=3)]
M=sum(F,[])+T
allforms={s:tuple((s>>j)&1 for j in range(12)) for s in range(4096)}
def admissible(m,U):return m&U==m
def mask_sum(*args):
    r=0
    for a in args:r|=a
    return r

def eliminate(ineq):
    # Row c represents c.w>=0. Strictness flag 1 represents c.w>0.
    while ineq:
        if (0,)*12 in ineq:
            if ineq.pop((0,)*12):return False
            if not ineq:break
        def key(i):
            p=sum(r[i]>0 for r in ineq)
            m=sum(r[i]<0 for r in ineq)
            return (p*m,-p-m) if p+m else (10**20,0)
        i=min(range(12),key=key)
        P=[r for r in ineq if r[i]>0]
        Q=[r for r in ineq if r[i]<0]
        new={r:v for r,v in ineq.items() if not r[i]}
        for a in P:
            for b in Q:
                r=tuple(a[i]*y-b[i]*x for x,y in zip(a,b))
                g=gcd(*r)
                if g>1:r=tuple(x//g for x in r)
                flag=ineq[a] or ineq[b]
                if not any(r) and flag:return False
                new[r]=new.get(r,False) or flag
        ineq=new
    return True

def possible(N,P):
    rows={allforms[v]:False for v in P}
    for v in N:
        if isinstance(v,int):rows[tuple(-x for x in allforms[v])]=True
        else:
            t,s=v
            rows[tuple(y-x for x,y in zip(allforms[t],allforms[s]))]=True
    return eliminate(rows)

def run():
    count=Counter()
    # Exchange of the two vertices in each pair normalizes the first
    # two chosen flips to type 0. The last type can be 0 or 1.
    for d in (0,1):
        init={F[0][0],F[1][0],F[2][d]}
        must=mask_sum(*init)
        for S in range(4096):
            if not admissible(must,S):continue
            actions=[[(t^a,s) for t in T if t&a and admissible(t^a,S)]
                     for j in range(12) if S>>j&1 for s,a in [(1<<j,1<<(j^3))]]
            if any(not a for a in actions): continue
            allowed=[s for s in M if admissible(s,S)]
            opts=set()
            for L in range(4096):
                if not all((q&L).bit_count()%2 for q in init):continue
                opts.add(frozenset(q for q in allowed if not (q&L).bit_count()%2))
            opts=[p for p in opts if not any(t<p for t in opts)]
            for A in set(frozenset(init.union(a)) for a in product(*actions)):
                count['choices']+=1
                # If a negative flip contains edge s, the strict alternative
                # t for s gives a negative triangle t+(opposite of s).
                forced={t|(1<<((s.bit_length()-1)^3)) for t,s in
                        (z for z in A if not isinstance(z,int)) if s&must}
                for P in opts:
                    if forced&P:
                        count['direct']+=1
                        continue
                    count['systems']+=1
                    if possible(A,P):
                        print('possible',d,S,A,P,flush=True)
                        return
    print('no systems',count)
if __name__=='__main__':run()

