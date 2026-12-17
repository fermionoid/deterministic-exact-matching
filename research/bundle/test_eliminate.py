"""Independent matching enumeration for small graphs and cross-checks on permuted ones."""
from itertools import combinations
from random import Random
from collections import Counter
from hashlib import sha256

from blind import shores,table
from eliminate import eliminate
from test_blind import renamed
from test_response import enumerate_pm,sign

def small(seed,count):
    rng=Random(seed)
    stats=Counter()
    p=1009
    for i in range(count):
        n=2*(i%6)
        es=[(u,v,rng.randrange(2)) for u,v in combinations(range(n),2) if rng.random()<.48]
        if es and i%3==1:
            a,b,c=rng.choice(es)
            es.extend([(b,a,c),(b,a,1-c)])
        rng.shuffle(es)
        w=[rng.randrange(-4,5) for _ in es]
        truth=Counter()
        unit=Counter()
        mod=Counter()
        for pm in enumerate_pm(n,es):
            r=sum(es[e][2] for e in pm)
            s=sign(pm,es)
            truth[r]+=1
            unit[r]+=s
            for e in pm:
                s*=w[e]
            mod[r]+=s
        for r in range(n//2+1):
            out=eliminate(n,es,r,w,p=p)
            assert out['count']==truth[r]
            assert out['unit']==unit[r]
            assert out['residue']==mod[r]%p
            stats['targets']+=1
            stats[out['answer']]+=1
    return dict(stats)


def raw(mask,q,seed,expected):
    n,edges,target=renamed(mask,q,seed)
    p=1000003
    w=table(n,edges,p=p)
    side,balanced=shores(n,edges)
    assert balanced
    # Put the recovered shores first and second for the sign comparison.
    vs=sorted(range(n),key=side.__getitem__)
    pos={v:i for i,v in enumerate(vs)}
    data=eliminate(n,[(pos[u],pos[v],c) for u,v,c in edges],target,w,p=p,max_width=13)
    if data['answer']=='unknown':
        return data
    h=n//2
    value=((-1)**(h*(h-1)//2)*data['residue'])%p
    assert value==expected
    assert not data['unit']
    bits=f'{mask:04b}'
    truth=sum(int(bits[i])+int(bits[j])==1 for i,j in [(0,3),(1,2)])
    assert data['count']==truth*658*2**(5*(2*q+1))
    ids=data.get('matching',[])
    if ids:
        assert sorted(v for e in ids for v in edges[e][:2])==list(range(n))
        assert sum(edges[i][2] for i in ids)==target
    return dict(mask=mask,answer=data['answer'],size=len(ids),width=data['width'],peak=data['peak'],
                count=data['count'],residue=value,matched=sha256(str(ids).encode()).hexdigest()[:16])


def run(kind,x=0,y=0,z=0,r=0):
    if kind=='small':return small(x,y)
    if kind=='raw':return raw(x,y,z,r)
    raise ValueError(kind)

if __name__=='__main__':
    import sys,json
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
