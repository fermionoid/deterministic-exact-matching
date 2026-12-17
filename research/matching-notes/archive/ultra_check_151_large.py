"""Full direct solve of the q=67 family from round 150 and a branch with one pin."""
from ultra_check_150_late import example
import odd_joins as o

def verify(n,E,T,r,q,p,keys):
    stats={}
    x=o.solve(n,E,T,r,q,p,stats)
    assert x is not None and 0<=x<1<<len(E)
    parity=c=0
    for i,(a,b,w) in enumerate(E):
        if (x>>i)&1:
            parity^=(1<<a)^(1<<b)
            c+=w
    assert parity==T and (c-r)%q==0 and all(stats[t] for t in keys)
    print('n/m/q/p/weight/selected',n,len(E),q,p,c,x.bit_count(),stats,flush=True)
    return x
if __name__=='__main__':
    n,E=example(11)
    # The 18-edge rims exceed the 14-bit size threshold. After pinning
    # a loop, the active graph is the q=11 example with a forced bridge.
    F=[(n,n,1),(n,n+1,-3)]+[(a,b,w*11) for a,b,w in E]
    x=verify(n+2,F,3<<n,20,121,11,['small','pack'])
    assert x&3==3
    n,E=example(67)
    verify(n,E,0,2,67,67,['pack'])
