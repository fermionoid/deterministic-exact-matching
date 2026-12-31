"""Reproduce the exact finite exclusions. Optional --native uses the local accelerator."""
import sys
import ultra_check_51_price as lp
import ultra_check_51_joint as joint
import ultra_check_51_eight as eight
if __name__=='__main__':
    if '--native' in sys.argv:lp.accelerate()
    for k in range(2):assert not eight.audit(k)
    for k in range(5):assert not joint.audit(k)
    assert not joint.audit(5,[(True,0)])
    # Asymmetric pairs with delta=1 and five common F edges.
    k=5
    for same,d in [(False,1),(True,2)]:
        for r in joint.first(k):
            if len(r[0])!=k:continue
            for s in joint.second(k):
                if len(s[0])==k:assert not joint.allowed(r,s,same,d)
        print('exceptional-pair tests',k,same,d,joint.stats[k,same,d,0],flush=True)
    print('all complete')
