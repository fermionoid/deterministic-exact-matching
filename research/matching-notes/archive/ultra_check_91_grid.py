"""Look for a failed four-path grid bypass from signed switches."""
from ultra_check_91_clique import allrows,canonical,signed,fail
from ultra_check_91_switches import graph,matcher
from collections import Counter
from itertools import combinations,permutations


def grids(rows):
    for i,j,a,b in permutations(range(4)):
        chain=(i,b,a,j)
        for mask in range(16):
            P=[list(rows[t]) if not (mask>>p&1) else [v^1 for v in rows[t][::-1]]
               for p,t in enumerate(chain)]
            ct=[set(P[u])&set(P[v]) for u,v in ((0,3),(0,1),(1,2),(2,3))]
            if not all(ct):
                continue
            z,x,y,w=[next(iter(h)) for h in ct]
            if not all(P[p].index(g)<P[p].index(h) for p,(g,h) in enumerate(((x,z),(x,y),(y,w),(z,w)))):
                continue
            W=(P[0][:P[0].index(x)]+P[1][P[1].index(x):P[1].index(y)]
               +P[2][P[2].index(y):P[2].index(w)]+P[3][P[3].index(w):])
            yield P,W,(z,x,y,w)


if __name__=="__main__":
    c=Counter()
    best=None
    for order in allrows(4):
        for sig in range(64):
            rows=canonical(signed(order,sig),range(4))
            if not fail(rows,2):
                continue
            for P,W,marks in grids(rows):
                D,rr=graph(P,6)
                can=matcher(D)
                z=marks[0]
                block=(z,z^1)
                if can([(rr[0][0],rr[3][1]),block]):
                    continue
                termini=rr[0]+rr[3]
                f=sum(can([(u,v),block]) for u,v in combinations(termini,2))
                c[f]+=1
                if not best or f<best[0]:
                    best=(f,P,W,marks,termini)
    print(c,best)

