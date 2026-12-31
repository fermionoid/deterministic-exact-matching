"""Necessary finite system for disjoint interior improvements using private pairs."""
from itertools import combinations, product, permutations
from functools import lru_cache
from collections import Counter


def track_orders(n, bits):
    seq = []
    for i in range(n):
        l, r = list(range(i)),list(range(i+1,n))
        if bits&1: l.reverse()
        if bits&2: r.reverse()
        seq.append((r+l) if bits&4 else (l+r))
    return seq


def patterns(seq):
    n=len(seq)
    pairs=list(combinations(range(n),2))
    loc=[{v:t for t,v in enumerate(row)} for row in seq]
    # First n coordinates are full path costs A_i, next coordinates prefix sums C_ij.
    for switches in product((0,1,-1),repeat=len(pairs)):
        row = [[None]*n for _ in range(n)]
        possible = True
        for (i,j),z in zip(pairs,switches):
            if not z: continue
            for u,v in ((i,j),(j,i)):
                h=loc[u][v]
                a,b=int(z==1),int(z==-1)
                if row[u][h] not in (None,a) or row[u][h+1] not in (None,b):
                    possible=False
                    break
                row[u][h],row[u][h+1]=a,b
            if not possible:break
        if not possible:continue
        free=[]
        for i,path in enumerate(row):
            if not any(x is not None for x in path):
                free.append(i)
                continue
            v=next((t for t,x in enumerate(path) if x is not None))
            for t in range(v):
                path[t]=path[v]
            for t in range(v+1,n):
                if path[t] is None:
                    path[t]=path[t-1]
                elif not switches[pairs.index(tuple(sorted([i,seq[i][t-1]])))] and path[t]!=path[t-1]:
                    possible=False
                    break
            if not possible:break
        if not possible:continue
        for extra in [-1]+free:
            # Among all through tracks at most one may be active.
            for i in free:
                row[i]=[int(i==extra)]*n
            if any(not z and row[i][loc[i][j]] and row[j][loc[j][i]]
                   for (i,j),z in zip(pairs,switches)):continue
            for first in (0,1): # 1 = the distinguished gap uses Y
                prev=first
                for p in row:
                    if any(p):
                        if p[0]!=prev:break
                        prev=p[-1]
                else:
                    if prev==first:
                        yield (first,)+tuple(p[-1] for p in row)+switches


def test(n, bits, report=False):
    import z3 as z
    rows=list(patterns(track_orders(n,bits)))
    r=1+n+n*(n-1)//2
    a=[z.Real('x%d'%j) for j in range(r)]
    p=[z.Bool('p%d'%j) for j in range(r)]
    sol=z.Solver()
    sol.add(a[0]>0,p[0])
    for i in range(1,n+1):
        sol.add(a[i]<0,p[i])
    for row in rows:
        if not any(row[1:]):continue
        f=[p[i] for i,x in enumerate(row) if x]
        odd=f[0]
        for v in f[1:]:odd=z.Xor(odd,v)
        val=sum(a[i]*x for i,x in enumerate(row) if x)
        tag='r'+''.join(str(x+1) for x in row)
        sol.assert_and_track(z.And(val>0,z.Implies(odd,val>a[0])),tag)
    t=sol.check()
    print(n,bits,len(rows),t,flush=True)
    if t==z.sat:
        M=sol.model()
        print([M[v] for v in a],[int(z.is_true(M[v])) for v in p])
    elif report:
        for v in sol.unsat_core():
            print(''.join('-0+'[int(k)] for k in str(v)[1:]))
    return t


if __name__=="__main__":
    for n in range(3,6):
        for i in range(8):test(n,i,False)
