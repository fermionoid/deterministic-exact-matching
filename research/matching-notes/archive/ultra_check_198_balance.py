"""Check joint_extension.md without the interval formula. Standard Python only."""
from itertools import combinations_with_replacement
from collections import Counter


def verify(m):
    q=(1<<(m+1))-1
    A=[1<<j for j in range(m+1)]
    p=pow(5,-1,q)
    # Exact residue sets, one explicit witness retained for each residue.
    sums=[{0:()}]
    for k in range(m):
        sums.append({(v+t)%q:a+(t,) for v,a in sums[-1].items() for t in A})
        assert set(sums[-1])=={x for x in range(1,q) if x.bit_count()<=k+1}
    assert all((a-b)%q!=5 for a in [0]+A for b in [0]+A)
    cases=0
    for choices in combinations_with_replacement(A,m):
        if (sum(choices)+m)%q:
            continue
        cases+=1
        moves=[(1+p*(t-1))%q for t in choices]
        assert all(moves)
        L=6*(m+1)
        walk=[]
        special=set()
        for j in moves:
            special.add(len(walk))
            walk.extend([0]+list(range(j,q)))
        L+=len(walk)%2
        walk.extend(list(range(q))*L)
        n=len(walk)
        r=n//2
        C=Counter(walk)
        sizes=[C[g] for g in range(q)]
        assert n==2*r and (r-p*m)%q==0
        assert min(sizes)>=L and max(sizes)<=L+m
        shifts={(c,p*(t-1)+c) for c in range(2) for t in A}
        old={(c,h%q) for c,h in shifts}
        special_U={(c,(c-p)%q) for c in range(2)}
        assert len({h for _,h in old|special_U})==2*(m+2)
        regular={(0,0),(1,1)}
        for i,g in enumerate(walk):
            F=old if i in special else regular
            assert (0,0) in F and (1,(walk[(i+1)%n]-g)%q) in F
        # Reconstruct flows from the group conservation equations t_g-t_{g-1}
        # and a single global sum. No intervals, winding or path expansion.
        def complete(new,choices_of_others):
            req=[(0,p*(t-1)%q,0) for t in choices_of_others]
            if new is not None:
                req.append(new)
            out=[0]*q
            inc=[0]*q
            count=r
            for g,b,c in req:
                out[g]+=1
                inc[b]+=1
                count-=c
            if any(inc[i]>sizes[i] for i in range(q)):
                return False
            pref=[]
            cur=0
            for i in range(q):
                cur+=inc[i]-out[i]
                pref.append(cur)
            assert cur==0
            step,rem=divmod(count-sum(pref),q)
            if rem:return False
            for i,x in enumerate(pref):
                if not 0<=step+x<=sizes[i]-out[i]:
                    return False
            return True

        assert complete(None,[0]*m)
        ways=Counter()
        tested=0
        for sp in (False,True):
            for g in (range(q) if not sp else [0]):
                rows=m if sp else sizes[g]-(m if g==0 else 0)
                for b in range(q):
                    dst=(b-g)%q
                    for c in (0,1):
                        mass=rows*sizes[b]
                        if (c,dst) in (old if sp else regular):
                            ways['H']+=mass
                            continue
                        needed=-(int(sp)+5*(dst-c))%q
                        sol=sums[m-int(sp)].get(needed)
                        if sol is None:
                            assert sp and (c,dst) in special_U
                            ways['U']+=mass
                        else:
                            assert not sp or (c,dst) not in special_U
                            assert complete((g,b,c),sol)
                            ways['repair']+=mass
                            tested+=1
        assert sum(ways.values())==2*n*n
        assert ways['U']==m*sum(sizes[j] for _,j in special_U)
        print("m",m,"n",n,"L",L,"H",ways['H'],"U",ways['U'],
              "repair",ways['repair'],"repair classes",tested,flush=True)
    assert cases

if __name__=="__main__":
    for k in (4,6):
        verify(k)

