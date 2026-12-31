"""Small cyclic classes with planted residue obstructions and witnesses."""
from itertools import combinations
from collections import Counter
from robust_integer import Instance


def run():
    log=Counter()
    for d in [3,4,5]:
        q=32
        n=d*q//2
        L=d-1
        base=[(i,j,(i//q+j//q)%d) for i,j in combinations(range(2*n),2)
              if (i//q+j//q)%d<2]
        sel=[0,1,7,24]
        for k in range(2,d):
            for mode in ('empty','shared','disjoint'):
                more=[] if mode=='empty' else [(sel[i] if mode=='disjoint' else 0,q-1-i,1)
                                                 for i in range(k)]
                E=base+more
                H=Instance(n,E)
                r=n//2+k
                status,y=H.solve(r,L,L+1)
                log[mode,status]+=1
                print(d,k,mode,status,H.trace,H.stats['forced'])
                if status=='YES':
                    assert mode=='disjoint' and H.verify(y) and H.weight(y)==r
                    assert set(range(len(base),len(E)))<=y
                if status=='NO':
                    assert mode!='disjoint' and y[0]==d
                    _,F,p,c,target=y
                    z=[(w-p[u]-p[v]-c)%d for u,v,w in E]
                    assert target==(r-sum(p.values())-n*c)%d
                    assert all(not v or F.intersection(E[j][:2]) for j,v in enumerate(z))
                    available=[i for i,v in enumerate(z) if v]
                    # The proof that k anomalies are needed does not
                    # depend on which gauge the implementation returns.
                    assert len(available)==len(more)
                    assert all(z[i]==1 for i in available)
                    assert target==k
                if k==2 and mode=='empty':
                    status2,y2=H.solve(r,L,L+1,d_limit=d-1)
                    assert status2!='NO'
                    log['limit',status2]+=1
    print(log)


def floats():
    n=24
    E=[(u,v,float((u<n)==(v<n))) for u,v in combinations(range(2*n),2)]
    try:
        print('float result',Instance(n,E).solve(n//2+1,1,2)[0])
    except TypeError as exc:
        print('float input boundary',exc)


if __name__=='__main__':
    run()
    floats()

