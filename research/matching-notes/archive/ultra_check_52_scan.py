"""Exact incidence search with minimal bags, verifying the necessary aggregate price test."""
from ultra_check_52_lift import places,config,mult,lifts,cuts
from ultra_check_52_cost import solve
from collections import Counter
def run(expand=False):
    hist=Counter();stages=Counter()
    for T,sp in places():
        shape=tuple(sorted(Counter(T).values(),reverse=True))
        if max(shape)>4:continue
        if expand and len(sp)!=1:continue
        for U in mult(sp):
            for st in config(T,sp,U):
                for a in (range(10) if expand else [None]):
                  for V,F,Z,W in lifts(T,sp,*st[:4],extra=a):
                    m,h,_,_=min(cuts(V,F,Z))
                    hist[shape,sum(U[:5]),m,h]+=1
                    if m==1:continue
                    r=solve(V,F,Z,'sum')
                    stages[shape,bool(r)]+=1
                    if r:
                        print('survivor',T,sp,U,V,F,Z,W,r,flush=True)
                        return
    print('extra pair' if expand else 'minimal lifts',sorted(hist.items()))
    print('aggregate',sorted(stages.items()))
if __name__=='__main__':
    import sys
    run('--extra' in sys.argv)
