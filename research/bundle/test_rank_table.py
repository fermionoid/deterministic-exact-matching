"""Checks of the rank-sensitive test and its unrestricted reduction."""
from itertools import combinations
from random import Random
from collections import Counter
from rank_table import bipartite_spectrum,path_lift,push_labels,pair_table
from test_response import blocks,enumerate_pm,sign
from palette import coefficient


def permute(n,es,seed):
    rng=Random(seed)
    labels=list(range(n))
    rng.shuffle(labels)
    es=[(labels[a],labels[b],w) for a,b,w in es]
    rng.shuffle(es)
    return es


def large(t,s,b):
    n,es,_=blocks(t,s,b,clique=False)
    seed=282771+t*1000+s*30+b
    es=permute(n,es,seed)
    # The routine receives no layout or planted target. Here the tester
    # compares the two ranks immediately below and at the predicted boundary.
    below=bipartite_spectrum(n,es,b)
    assert not any(below)
    high=2*t*s
    vals=bipartite_spectrum(n,es,b+1)
    refined=bipartite_spectrum(n,es,b+1,sidon=True)
    assert not any(vals[high+1:]) and not any(refined[high+1:])
    return dict(n=n,m=len(es),threshold=b+1,clique=t*s,feasible=high+1,
                visible=sum(bool(x) for x in vals),sidon=sum(bool(x) for x in refined),
                centre_residue=vals[t*s],below=0,levels=n//2+1)


def direct(seed,count):
    rng=Random(seed)
    stats=Counter()
    for rep in range(count):
        n=[2,4,6][rep%3]
        es=[(u,v,rng.randrange(2)) for u,v in combinations(range(n),2)
            if rng.random()<.41]
        if rep%7==0 and es:es.append(es[0])
        w=[rng.randint(-3,4) for _ in es]
        nn,ee=path_lift(n,es)
        ww=pair_table(ee,push_labels(n,w))
        old_matches=list(enumerate_pm(n,es))
        for r in range(n//2+1):
            oracle=0
            for pm in old_matches:
                if sum(es[i][2] for i in pm)==r:
                    v=sign(pm,es)
                    for i in pm:v*=w[i]
                    oracle+=v
            assert coefficient(nn,ee,ww,r)==(-1)**(n//2)*oracle
            stats['queries']+=1
            stats['nonzero']+=int(oracle!=0)
            stats['zero_with_solution']+=int(oracle==0 and any(
                sum(es[i][2] for i in pm)==r for pm in old_matches))
    return dict(stats)


def sum_obstruction():
    # Positions 10 and 7 pair up separately. On the cycle both alternating
    # products see exactly the same endpoint sums.
    rows=[9,6,5,8]
    cols=[1,2,4,3]
    es=[(rows[i]-1,cols[(i+j)%4]-1,0) for j in (0,1) for i in range(4)]+[(6,9,0)]
    pms=list(enumerate_pm(10,es))
    assert len(pms)==2 and sign(pms[0],es)!=sign(pms[1],es)
    sums=[sorted(es[i][0]+es[i][1]+2 for i in pm) for pm in pms]
    assert sums[0]==sums[1]
    for k in range(1,7):
        assert bipartite_spectrum(10,es,k)[0]==0
    repaired=bipartite_spectrum(10,es,2,sidon=True)[0]
    assert repaired
    return dict(sums=sums[0],sidon=repaired)


def run(kind,x=0,y=0,z=0):
    if kind=='direct':return direct(x,y)
    if kind=='large':return large(x,y,z)
    if kind=='sum':return sum_obstruction()
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
