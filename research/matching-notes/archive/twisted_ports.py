"""Exploration of two phase lifts for a prescribed change of parity."""
from collections import Counter
from itertools import combinations
import networkx as nx


def optimal(n,edges):
    g=nx.Graph()
    g.add_nodes_from(range(n))
    for e,(i,j,c) in enumerate(edges):
        if not g.has_edge(i,j) or g[i][j]['weight'] < -c:
            g.add_edge(i,j,weight=-c,e=e)
    pairs=nx.max_weight_matching(g,maxcardinality=True)
    if len(pairs)*2!=n:
        return None
    return tuple(sorted(g[i][j]['e'] for i,j in pairs))


def unpack(n,E,ids):
    inc=[[] for _ in range(n)]
    for t,e in enumerate(ids):
        i,j,w=E[e]
        inc[i].append((t,j))
        inc[j].append((t,i))
    if any(len(v)!=2 for v in inc):
        raise ValueError("not a two-factor")
    seen=set()
    cycles=[]
    for v in range(n):
        if v in seen:
            continue
        r=v
        c=[]
        last=None
        while r not in seen:
            seen.add(r)
            t,r=next(pair for pair in inc[r] if pair[0]!=last)
            c.append(ids[t])
            last=t
        cycles.append(tuple(c))
    return cycles


def lift(n,E,labels,active,tag,kind,pins=()):
    tag=set(tag)
    ports = lambda i,s: [2*i,2*i+1] if i in tag and not s else (
                 [] if i in tag else [2*i+s])
    idmap, edges=[],[]
    for e in sorted(active):
        a,b,c=E[e]
        for bit in (0,1):
            for x in ports(a,bit):
                for y in ports(b,bit^kind^(labels>>e&1)):
                    idmap.append(e)
                    edges.append((x,y,c))
    if pins:
        # Pinning is implemented by enumeration over lifted copies of each
        # required edge. Both copies must not be used by any pure solution
        # for a pinned non-base edge. A pin is a pair (edge, multiplicity).
        choices=[(set(),set())]
        for e,m in pins:
            options = list(combinations([i for i,a in enumerate(idmap) if a==e],m))
            new=[]
            for take,used in choices:
                for which in options:
                    ends={s for j in which for s in edges[j][:2]}
                    if len(ends)==2*m and not ends&used:
                        new.append((take|set(which),used|ends))
            choices=new
        flags={e for e,m in pins}
        ans=None
        for take,used in choices:
            rem={v:i for i,v in enumerate(sorted(set(range(2*n))-used))}
            skip=[i for i,(a,b,c) in enumerate(edges) if a in rem and b in rem and idmap[i] not in flags]
            pm=optimal(len(rem),[(rem[edges[i][0]],rem[edges[i][1]],edges[i][2]) for i in skip])
            if pm is None: continue
            ids=[idmap[i] for i in sorted(take)]+[idmap[skip[i]] for i in pm]
            cand=(sum(E[i][2] for i in ids),ids)
            if ans is None or cand<ans:ans=cand
        return ans
    pm=optimal(n*2,edges)
    if pm is None:
        return None
    return sum(edges[i][2] for i in pm),[idmap[i] for i in pm]


def trial(n,E,labels,T,pin=False,verbose=False,prune=True,flanks=False):
    """Return False for a certified NO, a witness for YES, or None.

    prune adds the original-graph test at each iteration. flanks adds the
    adjacent X edges to a non-X pin. Labels are an integer bit mask.
    """
    X=optimal(n,E)
    if X is None: return False
    a=sum(E[e][2] for e in X)
    if T<a: return False
    active=set(range(len(E)))
    mate={u:v for e in X for u,v in [E[e][:2],E[e][1::-1]]}
    base={u:e for e in X for u in E[e][:2]}
    def affordable(e):
        i,j,c=E[e]
        rem={u:k for k,u in enumerate(v for v in range(n) if v!=i and v!=j)}
        edges=[(rem[u],rem[v],w) for f in sorted(active)
               for u,v,w in [E[f]] if u in rem and v in rem]
        m=optimal(n-2,edges)
        return m is not None and c+sum(edges[k][2] for k in m)<=T
    def label(pm):return sum(labels>>e&1 for e in pm)%2
    def run(v,kind,pins):
        ans=lift(n,E,labels,active,[v],kind,pins)
        if not ans or ans[0]>T+a:return False
        w,ids=ans
        cycles=unpack(n,E,ids)
        if all(len(c)%2==0 for c in cycles):
            Y=[e for c in cycles for e in c[0::2]]
            if label(Y)==label(X):
                Y=[e for c in cycles for e in c[1::2]]
            assert label(Y)!=label(X) and sum(E[e][2] for e in Y)<=T
            return Y
        if verbose:
            print(v,kind,w,[len(c) for c in cycles if len(c)%2])
        return None
    while True:
        if prune:
            active-={e for e in active-set(X) if not affordable(e)}
        clean=set()
        for v in sorted({x for e in active-set(X) for x in E[e][:2]}):
            for k in (0,1):
                a1=run(v,k,[])
                if a1 is False:
                    clean.update([v,mate[v]])
                    break
                if a1:
                    return a1
        drop={e for e in active-set(X) if clean.intersection(E[e][:2])}
        if not drop and (pin or flanks):
            for e in sorted(active-set(X)):
                pins=[(e,1)]
                if flanks:
                    pins.extend((f,1) for f in sorted({base[u] for u in E[e][:2]}))
                for v in E[e][:2]:
                    for k in (0,1):
                        a1=run(v,k,pins)
                        if a1 is False:
                            drop.add(e)
                            break
                        if a1:return a1
        if not drop:
            return False if active==set(X) else None
        active-=drop


if __name__=="__main__":
    from defect_orientation import load_case_04
    z,s=load_case_04()
    for t in [-26,-18,-10,-3,-2,-1,0]:
        for p in (False,True):
            print(t,p,trial(z.n,z.E,s,t,p),flush=True)
