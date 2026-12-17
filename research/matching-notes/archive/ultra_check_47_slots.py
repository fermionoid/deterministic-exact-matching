from ultra_check_47_common import *
from itertools import combinations_with_replacement
def split(E,i):
    G=list(E)
    n=1+max(map(max,G))
    a,b=G[i]
    G[i]=(a,n)
    G.extend([(n,n+1),(n+1,b)])
    return G
def test(E,stats):
    E=[tuple(sorted(e)) for e in E]
    n=1+max(map(max,E))
    P=pms(n,E);m=len(E)
    a=[sum(p>>i&1 for p in P)//2 for i in range(m)]
    assert len(P)==6 and all(1<=t<=2 for t in a)
    A=mask(i for i,t in enumerate(a) if t==1)
    for e in combinations(range(n),2):
        if e in E:continue
        Q=[p for p in pms(n,E+[e]) if p>>m]
        if not Q:continue
        stats['extensions']+=1
        for i in bits(A):
            if not any(q>>i&1 for q in Q):continue
            stats['edge_pairs']+=1
            S=[q for q in Q if not (q>>i&1)]
            forced=list(P)+S
            if len(rank(forced+[A]))==len(rank(forced)):continue
            stats['not_killed']+=1
            if stats['not_killed']<3:print('pending',n,E,i,e,len(S))
            # Look for a pair of half-sums of six PM.
            for B in combinations([p for p in forced if not (p>>i&1)],6):
                b=[sum(p>>j&1 for p in B) for j in range(m+1)]
                if any(z%2 for z in b) or b[-1]!=2:continue
                L=mask(j for j,t in enumerate(b) if t%4)
                if len(rank(forced+[A^L,L]))==len(rank(forced+[A^L])):continue
                stats['labels']+=1
                print('candidate',E,i,e,a,b,B,flush=True);return False
    return True
if __name__=='__main__':
    for k in range(1,5):
        stats=Counter()
        for items in combinations_with_replacement(range(15),k):
            if 0 not in items:continue
            E=pet()
            for i in items:E=split(E,i)
            if not test(E,stats):quit()
        print(k,stats,flush=True)
