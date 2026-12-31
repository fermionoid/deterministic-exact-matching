from ultra_check_23_cases import *


def random_trials():
    rng=Random(23017)
    stats=Counter()
    diff=False
    for n in (4,6,8,10,12):
        for case in range(120):
            edges=[(a,b,rng.randrange(-4,5),rng.randrange(2)) for a,b in twos(n)
                   if rng.random()<min(.65,3.6/n) or a%2==0 and b==a+1]
            for _ in range(rng.randrange(3)):
                a,b,w,p=rng.choice(edges)
                edges.append((b,a,w+rng.randrange(-1,2),rng.randrange(2)))
            rng.shuffle(edges)
            H=Check(n,edges)
            audit=H.interval_audit()
            if audit:
                m,F,R,B=audit
                stats['two parities']+=1
                stats['at least one failure']+=bool(F)
                stats['hypothesis nonvacuous']+=bool(F) and all(x[4]==2 for x in F)
                stats['short failures']+=sum(x[4]==2 for x in F)
                stats['large failures']+=sum(x[4]>2 for x in F)
            trace=case<12
            found=H.implementation(nx=True,trace=trace)
            stats['nx default']+=1
            if trace:
                restricted=H.reference(True)
                assert found==restricted,(edges,found,restricted)
                stats['full state comparison']+=1
                wide=H.reference(False)
                if wide!=found:
                    stats['different final table']+=1
                    if not diff:
                        diff=True
                        print('different',n,case,edges,H.truth)
                        print([(k,found.get(k),v) for k,v in wide.items() if found.get(k)!=v][:4])
        print('through',n,stats,flush=True)


def structured():
    stats=Counter()
    for n in [3,4]:
        base=[(2*i,2*i+1,0,0) for i in range(n)]+[(2*i+1,(2*i+2)%(2*n),4,int(i==n-1)) for i in range(n)]
        extra=[(2*i+a,2*j+a) for i,j in twos(n) for a in [0,1]]
        alphabet=[0,1,2] if n==3 else [0,1]
        for pat in product(alphabet,repeat=len(extra)):
            E=base+[(x,y,1,t-1) for (x,y),t in zip(extra,pat) if t]
            H=Check(2*n,E)
            audit=H.interval_audit()
            stats['all']+=1
            if audit:
                m,F,R,B=audit
                stats['two parities']+=1
                stats['hypothesis nonvacuous']+=bool(F) and all(x[4]==2 for x in F)
                stats['short failures']+=sum(x[4]==2 for x in F)
                stats['short witnesses']+=sum(len(x[5]) for x in F)
                stats['large failures']+=sum(x[4]>2 for x in F)
                if F and all(x[4]==2 for x in F) and stats['tested']<150:
                    H.implementation(nx=False)
                    stats['tested']+=1
        print('structured through',n,stats,flush=True)


if __name__=='__main__':
    structured()
    random_trials()
