"""Small explicit whole-matching oracle, independent of trace evaluation."""
from collections import Counter
from itertools import combinations,permutations,product
from random import Random
from blue_slots import Templates,profiles,decide
from blue_pf import pf


def oracle(n,B,R):
    E=B+R
    adj=[[] for i in range(n)]
    for i,(a,b) in enumerate(E):
        adj[a].append((b,i))
    def rec(mask,used,s):
        if not mask:
            yield tuple(i-len(B) for i in used if i>=len(B)),sum(1<<i for i in used if i<len(B)),s
            return
        lo=mask&-mask
        for v,i in adj[lo.bit_length()-1]:
            if not mask>>v&1:
                continue
            sg=(-1)**(((mask&((1<<v)-1)).bit_count()-1)%2)
            yield from rec(mask^lo^(1<<v),used+[i],s*sg)
    return list(rec((1<<n)-1,[],1))


def inspect(n,B,R,k,stats,rng):
    pm=[a for a in oracle(n,B,R) if len(a[0])==k]
    data=Templates(n,B,R,k)
    sc=data.reg.scores
    jobs=list(data.jobs())
    stats['templates']+=len(jobs)
    stats['instances']+=1
    stats['yes']+=bool(pm)
    def rating(red,mask):
        return sum(w for i,w in enumerate(sc[:len(B)]) if mask>>i&1)+sum(
               sc[len(B)+v] for e in red for v in R[e])
    best=max((rating(r,z) for r,z,_ in pm),default=-1)
    good=Counter()
    all_at_two=Counter()
    for idx,(sign,slots) in enumerate(jobs):
        expected=Counter()
        p=2
        for red,mask,sig in pm:
            for row in permutations(red):
                terms=[slot.get(e,[]) for e,slot in zip(row,slots)]
                if not all(terms): continue
                for a in product(*terms):
                    z=sum(t for g,t in a)-mask
                    g=sign*sig
                    for t,v in a: g*=t
                    stats['choices']+=1
                    if z==0:
                        if g!=1: raise ValueError(('wrong sign',B,R,k))
                        good[red,mask]+=1
                    elif z%p==0:
                        stats['collision']+=1
                        stats['negative']+=g==-1
                    if z%p==0: expected[rating(red,mask)]+=g
        if (n<=6 and len(jobs)<50) or rng.randrange(len(jobs))<2:
            if data.evaluate((sign,slots),p)!={e:w for e,w in expected.items() if w}:
                raise ValueError(('Pfaffian mismatch',n,B,R,k))
            stats['trace']+=1
        all_at_two.update(expected)
    for red,mask,s in pm:
        if good[red,mask]>1 or rating(red,mask)==best and good[red,mask]!=1:
            raise ValueError(('certificate count',n,B,R,k,red,mask,good))
        stats['best']+=rating(red,mask)==best
    if pm and not all_at_two[best]: stats['only_p2_fails']+=1
    if pm and len(jobs)<100:
        assert data.solve()
        stats['full_yes']+=1
    if not pm and len(jobs)<25:
        assert not data.solve()
        stats['full_no']+=1
        if jobs: stats['nonempty_no']+=1


if __name__=='__main__':
    rng=Random(81793)
    stats=Counter()
    for n,count in [(2,15),(4,120),(6,125),(8,35)]:
        for _ in range(count):
            E=list(combinations(range(n),2))
            B=sorted(rng.sample(E,rng.randint(0,min(len(E),n+1))))
            R=sorted(rng.sample(E,rng.randint(1,min(n+2,len(E)))))
            k=rng.randint(1,min(2,n//2))
            inspect(n,B,R,k,stats,rng)
            if decide(n,[(x,y,0) for x,y in B],0)!=bool(oracle(n,B,[])):
                raise ValueError("all-blue root")
        print(n,stats,flush=True)
    for _ in range(4):
        R=[(0,1),(2,3),(4,5)]
        B=sorted(rng.sample(list(combinations(range(6),2)),3))
        inspect(6,B,R,3,stats,rng)
    print('done',stats)

    E=[(i,i+1,1) for i in range(0,1200,2)]
    from blue_slots import witness, subset_decide
    assert decide(1200,E,600) and witness(1200,E,600)==list(range(600))
    assert not decide(1200,E[:-1]+[(0,1199,1)],600)
    for blue,k in [(["04","05","13","25","35"],2),
                    (["01","03","04","05","14","15","24","25","35"],3)]:
        assert not decide(6,[(int(a),int(b),0) for a,b in blue]+
                          [(0,1,1),(0,3,1),(1,5,1)],k)
    count=0
    for n in (4,6,8,10):
        E=list(combinations(range(n),2))
        for _ in range(75):
            B=sorted(rng.sample(E,rng.randint(0,len(E)//2)))
            R=sorted(rng.sample(E,rng.randint(0,len(E)//2)))
            feasible={len(r) for r,z,s in oracle(n,B,R)}
            for k in range(n//2+1):
                assert subset_decide(n,B,R,k)==(k in feasible)
                count+=1
    print('stack and both slow NO examples passed, subset checks',count)
