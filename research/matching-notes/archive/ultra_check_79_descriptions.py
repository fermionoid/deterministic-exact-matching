"""Join locally legal states for a fixed tuple to probe wrong descriptions.
This test searches even ancestors that differ without imposing exact equality."""
from ultra_check_79_regions import *
from math import prod

def candidates(R,ordered):
    ends=[u for e in ordered for u in e]
    paths=[R.path(x) for x in ends]
    def split(roles,dep):
        if len(roles)==1:
            i=roles[0]
            node=ends[i]
            state=code(R.D[node],1<<node)
            yield (i,node,state,0,1,roles,(),('leaf',i,state))
            return
        for d in range(dep,min(len(paths[i]) for i in roles)):
            left=tuple(i for i in roles if paths[i][d]==0)
            right=tuple(i for i in roles if paths[i][d]==1)
            if not left or not right:continue
            def incl(group):
                for rep,node,st,enc,sg,ordr,diff,history in split(group,d+1):
                    start=R.anc[ends[rep]][d+1]
                    for top,v,t in R.rev[start,node,st]:
                        yield rep,top,enc+v,sg*t,ordr,diff,history
            for l,r in product(incl(left),incl(right)):
                node=R.anc[ends[l[0]]][d]
                merged=R.merge(node,l[1],r[1])
                if merged is None:continue
                top,sign,_=merged
                ordr=l[4]+r[4]
                diff=tuple(node-R.anc[ends[i]][d] for i in ordr[1:])+l[5]+r[5]
                hist=('branch',d,top,l[1],r[1],l[6],r[6])
                yield l[0],node,top,l[2]+r[2],sign*l[3]*r[3],ordr,diff,hist
    for rep,node,st,enc,sg,ordr,diff,hist in split(tuple(range(len(ends))),0):
        result=R.table.get((R.root,node,0,st))
        if result is None:continue
        S,sign,_=result
        yield hist,enc+S,sign*sg*par(ordr),diff

def encode(R,ordered,diff,S):
    D=(1<<(R.N+10))*(R.N+len(ordered)+2)**3
    return sum(d*D**j for j,d in enumerate((*diff,S)))

def check(R,ordered):
    possible=R.complete(ordered)
    if not possible:return None
    desc=list(candidates(R,ordered))
    assert len({h for h,_,_,_ in desc})==len(desc)
    best=max(s for s,sign in possible.values())
    for S,(score,sign) in possible.items():
        accepted=[sg for h,enc,sg,diff in desc if enc==S and not any(diff)]
        assert accepted==[sign] or (not accepted and score<best)
        for h,enc,sg,diff in desc:
            z=encode(R,ordered,diff,enc-S)
            assert (z==0)==(enc==S and not any(diff))
    return possible,desc,best

def search():
    rng=Random(7902)
    stats=Counter()
    samples=set()
    # Include all-blue-empty, disconnected, isolated and full-red cases.
    for i in range(320):
        n=rng.choice((4,6,8))
        edges=list(combinations(range(n),2))
        blue=rng.sample(edges,rng.randrange(min(7,len(edges))+1))
        tree=random_tree(n+len(blue),rng)
        R=Regions(n,blue,tree)
        for k in range(1,n//2+1):
            for X in combinations(range(n),2*k):
                order=list(X)
                rng.shuffle(order)
                red=tuple(tuple(sorted(e)) for e in zip(order[::2],order[1::2]))
                case=check(R,red)
                if not case:continue
                possible,desc,best=case
                stats['tuples']+=1
                stats['PM']+=len(possible)
                for S,(score,sign) in possible.items():
                    stats['best per tuple']+=int(score==best)
                    delta=Counter()
                    for h,enc,sg,diff in desc:
                        z=encode(R,red,diff,enc-S)
                        if not z:continue
                        stats['wrong']+=1
                        if score==best and sg*sign<0:
                            stats['negative wrong at best']+=1
                            for p in (2,3,5,7,11,13,17,19):
                                if z%p==0:delta[p]+=1
                            key=(bool(any(diff)),bool(delta))
                            if delta and key not in samples:
                                samples.add(key)
                                print('negative collision',n,blue,tree,red,S,score,sign,h,enc,sg,diff,z,dict(delta),flush=True)
    print(dict(stats))
if __name__=='__main__':
    search()
