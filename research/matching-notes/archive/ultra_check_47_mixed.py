from ultra_check_47_glue import *
from collections import defaultdict
def six_candidates(P,m):
    D=defaultdict(list)
    for i,j,k in combinations(range(len(P)),3):D[P[i]^P[j]^P[k]].append((i,j,k))
    A={}
    for bucket in D.values():
        for X,Y in combinations(bucket,2):
            if X[-1]>=Y[0]:continue
            T=X+Y
            Q=[P[j] for j in T]
            if len(rank(Q))!=5:continue
            b=tuple(sum(p>>j&1 for p in Q)//2 for j in range(m))
            z=parity(b)
            if b not in A:A[b]=set()
            A[b].update(T)
    R={}
    for b,I in A.items():
        q=[P[j] for j in I]
        if len(rank(q+[parity(b)]))>len(rank(q)):R[b]=q
    return R
def main(E):
    n=max(map(max,E))+1;m=len(E)
    P=pms(n,E)
    C=six_candidates(P,m)
    print('PM',len(P),'holes',len(C),flush=True)
    stats=Counter()
    for a,b in combinations(C,2):
        x,y=parity(a),parity(b)
        even=C[a]+C[b]
        Q=functionals(m,P,[(t,0) for t in even]+[(x,1),(y,1)])
        if not Q:continue
        stats['pairs']+=1
        if len(rank(list(P)+[x,y]))>len(rank(P)):continue
        found=LP(P,[list(a),list(b)],Q,stats)
        if found:
            U=[p for p in P if not any(not (a[i] or b[i]) for i in bits(p))]
            for s in range(1,1<<n,2):
                k=s.bit_count()
                if k<3 or k%2==0 or k>n-3:continue
                S=cut(E,s)
                if sum(a[j]+b[j] for j in bits(S))==6:
                    U=[p for p in U if (p&S).bit_count()==1]
            if all(lattice([row(p,m) for p in U],r) for r in (a,b)):
                print('found!',E,a,b,found,flush=True);return True
            stats['notJ']+=1
    print(stats,flush=True)
if __name__=='__main__':
    from ultra_check_47_gadget import gadget
    from ultra_check_47_fork import make
    for E,_ in [make(),gadget()]:main(E)
