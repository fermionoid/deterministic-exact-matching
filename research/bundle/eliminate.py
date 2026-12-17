"""A raw-graph cross-check for the vertex-labelled probes.

Independently computes counts, a physical witness and two signed sums by
vertex elimination. Uses no generating-instance metadata. Exponential in
the width of the order found, with an explicit guard for wide inputs.
"""
from heapq import heappush,heappop,heapify


def _order(n,es,cap):
    g=[set() for _ in range(n)]
    for a,b,c in es:
        if not (0<=a<n and 0<=b<n and a!=b and c in (0,1)):
            raise ValueError('bad edge')
        g[a].add(b)
        g[b].add(a)
    todo=[(len(row),a) for a,row in enumerate(g)]
    heapify(todo)
    seq=[]
    width=0
    while todo:
        d,a=heappop(todo)
        if g[a] is None or d!=len(g[a]):
            continue
        width=max(width,d)
        if width>cap:
            return None,width
        seq.append(a)
        vs=g[a]
        for b in vs:
            g[b].update(vs)
            g[b].discard(b)
            g[b].remove(a)
            heappush(todo,(len(g[b]),b))
        g[a]=None
    return seq,width


def _parity(seq):
    seen=set()
    sign=1
    for i in range(len(seq)):
        if i in seen:
            continue
        a=i
        while a not in seen:
            seen.add(a)
            a=seq[a]
            if a!=i:
                sign=-sign
    return sign


def _join(A,B,target,p):
    """Products of exterior terms with the forgotten vertices written first."""
    pa,ta=A
    pb,tb=B
    out={}
    for u,a in ta.items():
        for v,b in tb.items():
            if not set(u).isdisjoint(v):
                continue
            sign=(-1)**(len(u)*len(pb)+sum(x>y for x in u for y in v))
            lab=tuple(sorted(u+v))
            bucket=out.setdefault(lab,{})
            for i,(ca,sa,wa,ha) in a.items():
                for j,(cb,sb,wb,hb) in b.items():
                    r=i+j
                    if r>target:
                        continue
                    cnt=ca*cb
                    val=sign*sa*sb
                    mod=sign*wa*wb
                    if r in bucket:
                        c,s,w,h=bucket[r]
                        cnt+=c
                        val+=s
                        mod+=w
                    else:
                        h=ha if hb is None else hb if ha is None else (ha,hb)
                    bucket[r]=cnt,val,mod%p,h
    return pa+pb,{k:v for k,v in out.items() if v}


def eliminate(n,edges,r,weights,*,p=1000003,max_width=10):
    """Use the original numerical vertex order for the two Pfaffian signs."""
    edges=list(edges)
    if len(weights)!=len(edges):
        raise ValueError('one weight per edge')
    if n%2 or not 0<=r<=n//2:
        return dict(answer='no',count=0,unit=0,residue=0,width=0)
    seq,width=_order(n,edges,max_width)
    if seq is None:
        return dict(answer='unknown',width_lower_bound_for_order=width)
    index={v:i for i,v in enumerate(seq)}
    slots=[[] for _ in range(n)]
    one=(1,1,1,None)
    for e,(x,y,c) in enumerate(edges):
        u,v=sorted((index[x],index[y]))
        s=1 if seq[u]<seq[v] else -1
        row={():{0:one},(u,v):{c:(1,s,s*weights[e]%p,e)}}
        slots[u].append(([],row))
    final=([],{():{0:one}})
    peak=0
    for i in range(n):
        parts=slots[i]
        slots[i]=None
        parts.sort(key=lambda t:sum(map(len,t[1].values())))
        current=([],{():{0:one}})
        for part in parts:
            current=_join(current,part,r,p)
            peak=max(peak,sum(map(len,current[1].values())))
        past,table=current
        # i is the least live vertex. Move it behind the forgotten prefix.
        row={s[1:]:scores for s,scores in table.items() if s and s[0]==i}
        if not row:
            return dict(answer='no',count=0,unit=0,residue=0,width=width,peak=peak)
        part=past+[i],row
        nxt=min((s[0] for s in row if s),default=n)
        if nxt==n:
            final=_join(final,part,r,p)
        else:
            slots[nxt].append(part)
    order,g=final
    assert len(order)==n
    c,s,w,h=g.get((),{}).get(r,(0,0,0,None))
    sign=_parity([seq[j] for j in order])
    result=dict(answer='yes' if c else 'no',count=c,unit=s*sign,residue=w*sign%p,width=width,peak=peak)
    if c:
        todo=[h]
        ids=[]
        while todo:
            x=todo.pop()
            if x is None:
                continue
            if isinstance(x,int):
                ids.append(x)
            else:
                todo.extend(x)
        assert sorted(v for e in ids for v in edges[e][:2])==list(range(n))
        assert sum(edges[i][2] for i in ids)==r
        result['matching']=sorted(ids)
    return result
