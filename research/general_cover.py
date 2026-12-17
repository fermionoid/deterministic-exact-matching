"""A cover or a short improving cycle on a general red-blue matching.

The input is a list of physical (u,v,bit) edges and a list of indices
forming the reference matching. No Exact Matching or fractional oracle
is used. See general-cover.md for the size guarantee and its large
constants. An inconclusive custom scale is never a negative certificate.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from math import isqrt
import networkx as nx

from span_flow import assignment
from negative_cover import _components, _split


def vertices(E, ids):
    return {v for i in ids for v in E[i][:2]}


def validate(E, M):
    W = vertices(E, M)
    if (len(W)!=2*len(M) or any(not isinstance(i,int) or not 0<=i<len(E) for i in M)
        or any(u==v or u not in W or v not in W or c not in (0,1) for u,v,c in E)):
        raise ValueError('expected a loopless input and a perfect reference matching')


def optimum(E, V, overlap=None):
    """Minimize cost, or minimize edges outside a supplied partial matching."""
    if len(V)%2:
        return None
    H = nx.Graph()
    H.add_nodes_from(sorted(V))
    for i,(u,v,c) in enumerate(E):
        if u in V and v in V:
            w = -c if overlap is None else int(i in overlap)
            if not H.has_edge(u,v) or H[u][v]['weight']<w:
                H.add_edge(u,v,weight=w,index=i)
    F = nx.max_weight_matching(H,maxcardinality=True)
    if 2*len(F)!=len(V):
        return None
    return {H[u][v]['index'] for u,v in F}


def cost(E,F):
    return sum(E[i][2] for i in F)


def difference(E,M,A):
    """Alternating components. New edge i joins old edge i to i+1."""
    def table(F):
        return {v:(i,u) for i in F for u,v in (E[i][:2],E[i][1::-1])}
    mate,other = table(M),table(A)
    todo = M-A
    while todo:
        v = E[min(todo)][0]
        old,new = [],[]
        while mate[v][0] in todo:
            i,w = mate[v]
            j,v = other[w]
            todo.remove(i)
            old.append(i)
            new.append(j)
        yield old,new


class Short(Exception):
    def __init__(self,old,new):
        self.old,self.new=tuple(old),tuple(new)


class ScaleError(ValueError):
    """Only a diagnostic choice of the scale may exhaust the radius."""


def _barrier(H):
    def card(K):
        return len(nx.max_weight_matching(K,maxcardinality=True))
    r=card(H)
    free={v for v in H if card(H.subgraph(set(H)-{v}))==r}
    U={v for u in free for v in H[u]}-free
    return U,list(nx.connected_components(H.subgraph(set(H)-U)))


def separator(E,V,P,a,L):
    """Adaptive construction in augment-separator.md, with a two-hole P."""
    mate={x:y for i in P for x,y in (E[i][:2],E[i][1::-1])}
    roots=V-set(mate)
    assert len(roots)==2
    H=nx.Graph()
    H.add_nodes_from(sorted(V))
    H.add_edges_from((u,v) for u,v,c in E if u in V and v in V)
    W=len(V)
    for j in range(L+1):
        T=2*sum(80*a*(L+1)//(g+1) for g in range(j,L+1))+20
        nx.set_edge_attributes(H,{(u,v):int(mate.get(u)==v) for u,v in H.edges},'weight')
        def distance(A):
            F=nx.max_weight_matching(H.subgraph(A),maxcardinality=True)
            if 2*len(F)!=len(A):
                return len(V)+1
            return sum(mate.get(u)!=v for u,v in F)
        T=min(T,(distance(V)-2)//2)
        if T<5:
            raise ScaleError('insufficient augmentation length')
        d={v:min(distance(V-{r,v}) for r in roots if r!=v) for v in V}
        for t in range(T-4):
            S={v for v in V if d[v]<=t}
            Y={v for v in V if t<d[v]<=t+5}
            B=Y|{mate[v] for v in Y}
            u=min(len(S),W)
            later=min(len(S)+len(Y),W)
            g=(len(V)//later).bit_length()-1
            if g<j:
                continue
            alpha=a//(g+1)
            if alpha<1:
                continue
            D=S-B
            A={mate[v] for v in D if v in mate}-D
            F=V-(A|B|D)
            U,parts=_barrier(H.subgraph(D))
            X=U|A|B
            delta=len(X)-sum(len(C)%2 for C in parts)
            # Certify the final inequalities directly. An index need not
            # survive each sufficient counting test if it already works.
            if delta<0 or alpha*(delta+2)>6*u or alpha>3*u:
                continue
            if any(w in F for v in D for w in H[v]):
                continue
            big=max(parts,key=len,default=set())
            if 2*(len(V)-len(big))>=u:
                assert 2**g*u<=len(V) and len(V)-len(F)>=u
                return X,F,parts
            W=len(V)-len(big)
            H.add_edges_from(combinations(sorted(big),2))
            break
        else:
            raise ScaleError('no certified layer')
    raise ScaleError('too many clique restarts')


def slot_cycle(sizes,opts,q):
    """Least total cost at each exact slot length. Return a negative
    simple cycle of mass below q if present, otherwise None.
    Each option has form (source, destination, gain, physical choices).
    """
    adj=[[] for _ in sizes]
    for i,(u,v,w,_) in enumerate(opts):
        adj[u].append((i,v,w))
    best=None
    for root in range(len(sizes)):
        dp=[{} for _ in range(q)]
        dp[0][root]=(0,())
        for d in range(q):
            if best is not None and d>=best[0]:
                break
            for u,(val,path) in dp[d].items():
                e=d+sizes[u]
                if e>=q:
                    continue
                for i,v,w in adj[u]:
                    change=val+w
                    if v==root and change<0 and (best is None or e<best[0]):
                        best=e,path+(i,)
                    if v not in dp[e] or dp[e][v][0]>change:
                        dp[e][v]=(change,path+(i,))
    return best[1] if best else None


def split_slots(sizes,opts,a,L):
    """Remove entire slots when the directed distance argument cuts a copy."""
    owners=[]
    ends=[]
    adj=[]
    for j,count in enumerate(sizes):
        start=len(owners)
        owners.extend([j]*count)
        last=len(owners)-1
        ends.append((start,last))
        adj.extend((u,u+1) for u in range(start,last))
    adj.extend((ends[u][1],ends[v][0]) for u,v,_,_ in opts)
    out=[[] for _ in owners]
    back=[[] for _ in owners]
    for u,v in adj:
        out[u].append(v)
        back[v].append(u)
    cut=set()
    todo=list(_components(range(len(owners)),out,back))
    while todo:
        part=todo.pop()
        if len(part)<2:
            continue
        hit=_split(part,out,back,a,a*L)
        if hit:
            cut.update(owners[v] for v in hit)
            todo.extend(_components({i for i in part if owners[i] not in cut},out,back))
    return cut


@dataclass
class Engine:
    E: list
    q: int
    a: int
    R: int
    L: int
    trace: Counter

    def violation(self,M,A):
        E=self.E
        for old,new in difference(E,M,A):
            if len(old)<self.q and cost(E,new)<cost(E,old):
                raise Short(old,new)
        raise ArithmeticError('no short improvement in candidate')

    def slots(self,M,Z,parts):
        """Parts are odd. Each has exactly one reference edge to Z."""
        self.trace['regions']+=1
        E=self.E
        exits=[]
        old=[]
        for C in parts:
            F={i for i in M if C.intersection(E[i][:2])}
            exit_id,=[i for i in F if Z.intersection(E[i][:2])]
            exits.append(exit_id)
            old.append(F)
        index={next(iter(set(E[e][:2])&Z)):j for j,e in enumerate(exits)}
        assert len(index)==len(parts)==len(Z)
        sizes=list(map(len,old))
        opts=[]
        for j,C in enumerate(parts):
            for e,(v,w,b) in enumerate(E):
                if v in C:
                    v,w=w,v
                if v not in Z or w not in C:
                    continue
                mate=optimum(E,C-{w})
                if mate is not None:
                    choice=mate|{e}
                    opts.append((index[v],j,cost(E,choice)-cost(E,old[j]),choice))
        bad=slot_cycle(sizes,opts,self.q)
        if bad:
            prev=set().union(*(old[opts[i][0]] for i in bad))
            nxt=set().union(*(opts[i][3] for i in bad))
            self.violation(prev,nxt)
        removed=split_slots(sizes,opts,self.a,self.L)
        pos={i:j for j,i in enumerate(v for v in range(len(parts)) if v not in removed)}
        arcs=[(pos[u],pos[v],w) for u,v,w,ch in opts if u in pos and v in pos]
        dual=assignment(len(pos),arcs)
        fixed=removed|{i for i,j in pos.items() if dual.rows[j]+dual.cols[j]<0}
        self.trace['slot_pins']+=len(fixed)
        return {exits[i] for i in fixed}

    def separate(self,M,V,P):
        E=self.E
        X,F,parts=separator(E,V,P,self.a,self.L)
        self.trace['separators']+=1
        return self.process_parts(M,X,F,parts)

    def process_parts(self,M,X,F,parts):
        E=self.E
        slots=[]
        Z=set()
        residual=[F]
        for C in parts:
            cross={i for i in M if set(E[i][:2])&C and set(E[i][:2])&X}
            if len(C)%2 and len(cross)==1 and len(C)<=self.a:
                slots.append(C)
                e,=cross
                Z.update(set(E[e][:2])&X)
            else:
                residual.append(C)
        pins={i for i in M if set(E[i][:2]) & (X-Z)}
        remaining=M-pins
        if slots:
            pins.update(self.slots(remaining,Z,slots))
        for W in residual:
            inside={i for i in remaining if self.E[i][0] in W and self.E[i][1] in W}
            if inside:
                pins.update(self.run(inside))
        return pins

    def two_pins(self,M,A):
        E=self.E
        fixed=set()
        V=vertices(E,M)
        while cost(E,M)>cost(E,A):
            for e in list(sorted(M))+list(combinations(sorted(M),2)):
                cand={e} if isinstance(e,int) else set(e)
                T=optimum(E,V-vertices(E,cand))|cand
                if cost(E,T)>cost(E,A):
                    fixed.update(cand)
                    V-=vertices(E,cand)
                    M=M-cand
                    A=T-cand
                    break
            else:
                raise ArithmeticError('expected an improving dual constraint')
        self.trace['dual_pins']+=len(fixed)
        return fixed

    def run(self,M):
        E=self.E
        V=vertices(E,M)
        A=optimum(E,V)
        gap=cost(E,M)-cost(E,A)
        if gap==0:
            return set()
        for old,new in difference(E,M,A):
            if cost(E,new)<cost(E,old) and len(old)<self.q:
                raise Short(old,new)
        width=self.q-1-self.R
        if gap*width<=len(M)*self.R:
            return self.two_pins(M,A)
        for old,new in difference(E,M,A):
            n=len(old)
            if (cost(E,old)-cost(E,new))*width<=n*self.R:
                continue
            assert n>=self.q
            for j in range(n):
                before=old[j:]+old[:j]
                after=new[j:]+new[:j]
                if cost(E,before[:width])-cost(E,after[:width])<=self.R:
                    continue
                P=(M-set(before[:width+1]))|set(after[:width])
                assert len(vertices(E,P))==2*len(P)==len(V)-2
                repair=optimum(E,V,P)
                self.trace['windows']+=1
                if len(repair-P)<=self.R:
                    self.violation(M,repair)
                return self.separate(M,V,P)
        raise ArithmeticError('expected a violating circular window')


def _expand(E,M,z):
    """A reference slot of mass z[i] becomes ceil(n*z[i]/sum(z)) slots."""
    W=vertices(E,M)
    nxt=max(W)+1
    total=sum(z)
    owners={}
    out=[edge for i,edge in enumerate(E) if i not in M]
    for i,weight in zip(sorted(M),z,strict=True):
        length=(len(M)*weight+total-1)//total
        u,v,c=E[i]
        for j in range(length):
            last=j==length-1
            t=v if last else nxt
            owners[len(out)]=i
            out.append((u,t,c if j==0 else 0))
            if not last:
                out.append((t,t+1,0))
                u=nxt+1
                nxt+=2
    return out,owners


def _oracle(E,M,z,q,a,R,L,trace):
    big,owners=_expand(E,M,z)
    engine=Engine(big,q,a,R,L,trace)
    try:
        chosen=engine.run(set(owners))
    except Short as cycle:
        indices={owners[i] for i in cycle.old}
        if (len(cycle.old)>=q or
            len(M)*sum(v for i,v in zip(sorted(M),z) if i in indices)>=q*sum(z)):
            raise ArithmeticError('invalid light cycle')
        trace['light']+=1
        return False,indices
    return True,{owners[i] for i in chosen}


def _parameters(n,q):
    # At most 2n reference edges and 4n vertices in the stretched graph.
    L=(8*n-1).bit_length()
    a=isqrt(q//(L+1))
    R=512*a*(L+1)**2
    if a<4*(L+1) or q<=4*(R+1):
        return n,None
    cap=min(n,1152*n*L//a+4*n*R//(q-1-R)
            +2*n*L//a+16*n*(2*a*L+a)//q)
    return cap,(a,R,L)


def _check_cover(E,M,pins):
    available=vertices(E,M)-vertices(E,pins)
    if not pins<=M or cost(E,optimum(E,available))!=cost(E,M-pins):
        raise ArithmeticError('residual minimum disagrees')


def prune(E,M,pins):
    """Discard every redundant pin by one pass of ordinary optimizations."""
    pins=set(pins)
    V=vertices(E,M)
    for i in sorted(pins):
        test=pins-{i}
        if cost(E,optimum(E,V-vertices(E,test)))==cost(E,M-test):
            pins=test
    _check_cover(E,M,pins)
    return pins


def solve(edges,reference,*,trials=3):
    """Return reference edges blocking all cost-decreasing flips.

    A few optional tighter radii are tried before using the certified
    constants. A cheap short witness is safe for every radius. For a
    candidate cover the size cap and ordinary minimum are checked.
    """
    E=list(edges)
    M=set(reference)
    validate(E,M)
    if not isinstance(trials,int) or trials<0:
        raise ValueError('expected a nonnegative trial count')
    n=len(M)
    trace=Counter()
    if not n or cost(E,optimum(E,vertices(E,M)))==cost(E,M):
        return dict(pins=[],cap=0,trace={})
    for K in range(1,n+1):
        q=n//(4*K)
        cap,params=_parameters(n,q)
        z=[1]*n
        rounds=2*K*n.bit_length()
        for _ in range(rounds):
            found=None
            for j in range(min(trials,max(0,(q-2)//2))):
                a=max(1,isqrt(q)//2)
                R=max(1,min(q-2,(q-1)//2-j))
                try:
                    found=_oracle(E,M,z,q,a,R,(8*n-1).bit_length(),trace)
                except ScaleError:
                    trace['scale_misses']+=1
                    continue
                if not found[0] or len(found[1])<=cap:
                    trace['diagnostic']+=1
                    break
                found=None
            if found is None:
                if cap==n:
                    found=True,Engine(E,1,1,1,1,trace).two_pins(M,optimum(E,vertices(E,M)))
                    trace['direct']+=1
                else:
                    found=_oracle(E,M,z,q,*params,trace)
            ok,indices=found
            if ok:
                initial=len(indices)
                indices=prune(E,M,indices)
                trace['removed']+=initial-len(indices)
                if len(indices)>cap:
                    raise ArithmeticError('cap exceeded')
                return dict(pins=sorted(indices),cap=cap,guess=K,trace=dict(trace))
            z=[2*v if i in indices else v for i,v in zip(sorted(M),z)]
    raise ArithmeticError('the doubling bound was exhausted')
