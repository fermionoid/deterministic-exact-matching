"""Independent state-space verifier. Edges and positions are numbered from 0."""
from itertools import combinations
from collections import defaultdict,deque,Counter
from functools import lru_cache

def prepare(w,d,physical=False):
    m=len(w)//2
    letters=''.join(dict.fromkeys(w))
    assert len(letters)==m and all(w.count(a)==2 for a in letters)
    labels=[letters.index(a) for a in w]
    first=[w.index(a) for a in letters]
    last=[w.rindex(a) for a in letters]
    bystate={}
    cover={}
    keys={}
    groups=defaultdict(list)
    for ids in combinations(range(2*m-d),d):
        edges=tuple(i+j for i,j in enumerate(ids))
        x=sum(3<<i for i in edges)
        h=tuple((x>>i)&1 for i in range(2*m))
        c=tuple(h[i]+h[j] for i,j in zip(first,last))
        key=tuple((a,1 if h[i] else 2) if physical else a for a,i,j in zip(letters,first,last) if h[i]!=h[j])
        if len(key)>4:continue
        state=h if physical else c
        if state in bystate:continue
        bystate[state]=edges
        groups[key].append(state)
        keys[state]=key
        cover[state]=x if physical else sum(((1<<t)-1)<<(2*i) for i,t in enumerate(c))
    return bystate,cover,keys,groups


def closure(data):
    bystate,cover,keys,groups=data
    assert groups[()]
    good={k:set(sorted(v)) for k,v in groups.items() if k}
    bad=[cover[x] for x in groups[()]]
    while bad:
        drop=[]
        for k in list(good):
            good[k]={x for x in good[k] if all((cover[x]^y).bit_count()>4 for y in bad)}
            if not good[k]:
                drop.extend(cover[x] for x in groups[k])
                del good[k]
        bad=drop
    return {k:min(v) for k,v in good.items()}


def canonical(w,d):
    # Traverse all-blue/all-red alternating components. Start each by the
    # red edge at the least position of that component.
    m=len(w)//2
    mate=[w.rindex(a) if w.index(a)==i else w.index(a) for i,a in enumerate(w)]
    unseen=set(range(2*m)); tours=[]
    while unseen:
        u=min(unseen)
        trail=[]
        while u in unseen:
            v=u^1
            trail.append(min(u,v))
            unseen.remove(u);unseen.remove(v)
            u=mate[v]
        tours.append(trail)
    return tours


def bfs(w,d,data,starter=None,physical=False):
    bystate,cover,keys,groups=data
    if starter is None:starter=sum(canonical(w,d),[])[:d]
    x=sum(3<<i for i in starter)
    h=tuple(x>>i&1 for i in range(len(w)))
    c=h if physical else tuple(h[w.index(a)]+h[w.rindex(a)] for a in dict.fromkeys(w))
    todo=deque([c]); visited={keys[c]:c}
    if not keys[c]:return True,visited
    ordered=sorted(bystate)
    while todo:
        u=todo.popleft()
        for v in ordered:
            if (cover[u]^cover[v]).bit_count()>4:continue
            k=keys[v]
            if not k:return True,visited
            if k not in visited:
                visited[k]=v;todo.append(v)
    return False,visited


if __name__=='__main__':
    import sys
    w=sys.argv[1] if len(sys.argv)>1 else 'abcdacefdefb'
    d=int(sys.argv[2]) if len(sys.argv)>2 else 3
    for phys in (False,True):
        dat=prepare(w,d,phys);edge,bits,keys,groups=dat
        sol=closure(dat)
        ok,vis=bfs(w,d,dat,physical=phys)
        print('physical',phys,'targets',[(x,edge[x]) for x in groups[()]][:10],
              'states',len(edge),'keys',Counter(map(len,groups)),'retained',Counter(map(len,sol)),
              'all two retained',all(k in sol for k in groups if len(k)==2))
        tours=canonical(w,d)
        print('canonical',tours,ok,len(vis))
        if len(tours)==1:
            tr=tours[0]
            print('all starts',[bfs(w,d,dat,(tr+tr)[j:j+d],phys)[0] for j in range(len(tr))])
        if not phys and len(sol)<100:
            for k,v in sorted(sol.items()):
                print(''.join(k),''.join(map(str,v)),','.join(map(str,edge[v])))

