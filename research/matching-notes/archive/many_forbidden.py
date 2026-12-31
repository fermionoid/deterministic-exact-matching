"""Exact near matching with k forbidden holes or missing default spokes.

See many_forbidden.md. Edge ids index the input sequence. The core solver
returns {total_cost: (hole, added_cost, frozenset(edge_ids))}. The added
cost must belong to the list at the exposed vertex. Requires networkx.
"""
from collections import Counter
from itertools import combinations
from one_forbidden_hole import Solver


class Many(Solver):
    def __init__(self,n,E):
        super().__init__(n,E)
        self.inc=[[] for _ in range(n)]
        for i,(u,v,c) in enumerate(self.E):
            self.inc[u].append(i)
            self.inc[v].append(i)
        self.count=Counter()
        self.aux={}

    def parts(self,V):
        """Components after filtering by membership in a perfect matching."""
        if V in self.aux:return self.aux[V]
        adj={u:set() for u in V}
        for i,(u,v,c) in enumerate(self.E):
            if u in V and v in V and self.pm(V-{u,v}) is not None:
                adj[u].add(v);adj[v].add(u)
        todo=set(V)
        out=[]
        while todo:
            start=min(todo)
            todo.remove(start)
            Q={start}
            stack=[start]
            while stack:
                for v in adj[stack.pop()]:
                    if v in todo:
                        todo.remove(v);stack.append(v);Q.add(v)
            assert len(Q)%2==0
            out.append(frozenset(Q))
        self.aux[V]=out
        return out

    def tail(self,Q,k):
        """First and last k+1 attainable values, with an inner interval."""
        raw=self.pm(Q)
        top=self.pm(Q,True)
        a,b=self.value(raw),self.value(top)
        rows={a:raw,b:top}
        edges=[i for i,(u,v,c) in enumerate(self.E) if u in Q and v in Q]
        def finished():
            return all(a+j in rows and b-j in rows for j in range(k+1) if a+j<=b)
        for size in range(1,min(len(Q)//2,2*k)+1):
            if finished():break
            for chosen in combinations(edges,size):
                rem={v for i in chosen for v in self.E[i][:2]}
                if len(rem)!=2*size:continue
                for high in (False,True):
                    U=self.pm(Q-rem,high)
                    if U is None:break
                    Z=U|frozenset(chosen)
                    rows.setdefault(self.value(Z),Z)
                if finished():break
        vals=sorted(rows)
        actual={v:rows[v] for v in vals[:k+1]+vals[-k-1:]}
        expanded=dict(actual)
        if len(vals)>=2*k+2:
            for s in range(vals[k]+1,vals[-k-1]):expanded.setdefault(s,None)
        return expanded

    def partial(self,V,needed,M):
        """Depth-first generation without making k a recursion-stack limit."""
        stack=[(V,needed,M)]
        while stack:
            V,needed,M=stack.pop()
            if not needed:
                yield V,M
                continue
            u=min(needed)
            for f in reversed(self.inc[u]):
                v=self.other(f,u)
                if v in V:
                    stack.append((V-{u,v},needed-{u,v},M|{f}))

    def fill(self,Q,X,h,e,s,T):
        """Turn a synthetic interior cost into a real global witness."""
        d=self.default
        assert self.hole(self.V-Q,X)==h and not (Q&self.bad)
        vals=sorted(v for v,M in T.items() if M is not None)
        a,b=vals[0],vals[-1]
        k=len(self.bad)
        assert vals[k]<s<vals[-1-k]
        M=X|T[a]
        g=next(v for v in sorted(Q) if v in self.D)
        N=self.pm(self.V-{g})
        states={0:X}
        Z=X
        for f in self.route(self.V,M,N):
            if any(v in Q for v in self.E[f][:2]):
                bridge=f
                x=self.hole(self.V-Q,Z)
                j=self.other(f,x)
                assert j in Q
                break
            Z,_=self.move(self.V-Q,Z,f)
            states.setdefault(self.value(Z)-self.value(X),Z)
        else:raise AssertionError("no entrance")
        delta=self.value(Z)-self.value(X)
        u=s+e-d
        if delta>=u-a or delta<=u-b:
            lower=delta>=u-a
            self.count["prefix_low" if lower else "prefix_high"]+=1
            for z in (vals[:k+1] if lower else vals[-1-k:]):
                W=states[u-z]|T[z]
                v=self.hole(self.V,W)
                if v not in self.bad:return v,d,W
            raise AssertionError("too few distinct holes")
        self.count["inside"]+=1
        R=Q-{j}
        Y=self.active(R)[u-delta-self.E[bridge][2]]
        W=Z|Y|{bridge}
        v=self.hole(self.V,W)
        assert v in Q and v not in self.bad
        return v,d,W

    def realize(self,parts,tables,choice,M,h,e):
        cost=list(choice)
        free=[i for i,v in enumerate(cost) if tables[i][v] is None]
        while len(free)>1:
            self.count["shift"]+=1
            i,j=free[-2:]
            while tables[i][cost[i]] is None and tables[j][cost[j]] is None:
                cost[i]+=1;cost[j]-=1
            free=[i for i in free if tables[i][cost[i]] is None]
        X=M
        for i,v in enumerate(cost):
            if i not in free:X=X|tables[i][v]
        if not free:return h,e,X
        i=free[0]
        return self.fill(parts[i],X,h,e,cost[i],tables[i])

    def solve(self,options,default,*,verify_all=False):
        V=self.V
        if not (len(V)%2==1 and type(default) is int and default in (0,1)):
            raise ValueError("invalid instance")
        L={v:frozenset(options[v]) for v in V}
        if any(type(c) is not int or c not in (0,1) for costs in L.values() for c in costs):
            raise ValueError("invalid extra cost")
        self.default=default
        self.D={v for v in V if self.pm(V-{v}) is not None}
        if not self.D:return {}
        if self.split(V)[1]:raise ValueError("vertices outside active part")
        self.bad={v for v in self.D if default not in L[v]}
        k=len(self.bad)
        ans={}
        cache={}
        for h in sorted(self.D):
            if not L[h]:continue
            for R,M in self.partial(V-{h},self.bad-{h},frozenset()):
                if self.pm(R) is None:continue
                self.count["branch"]+=1
                parts=self.parts(R)
                tables=[]
                sums={0:()}
                for Q in parts:
                    if Q not in cache:cache[Q]=self.tail(Q,k)
                    T=cache[Q]
                    tables.append(T)
                    sums={v+z:choice+(z,) for v,choice in sums.items() for z in T}
                for e in sorted(L[h]):
                    for v,choice in sums.items():
                        t=v+self.value(M)+e
                        if t in ans and not verify_all:continue
                        g,f,N=self.realize(parts,tables,choice,M,h,e)
                        assert g==self.hole(V,N) and f in L[g] and t==self.value(N)+f
                        ans.setdefault(t,(g,f,N))
        return ans


def spectrum(n,E,options,default=0):
    solver=Many(n,E)
    return solver.solve(options,default)


def hub(n,E,o,default=0):
    """Full even-graph spectrum with original edge ids, including the spoke."""
    s=Solver(n,E)
    if n%2 or type(o) is not int or o not in s.V:raise ValueError("invalid hub")
    rename={v:i for i,v in enumerate(sorted(s.V-{o}))}
    spokes=[{} for _ in rename]
    local=[]
    original=[]
    for i,(u,v,w) in enumerate(s.E):
        if o in (u,v):
            spokes[rename[s.other(i,o)]].setdefault(w,i)
        else:
            local.append((rename[u],rename[v],w))
            original.append(i)
    rows=spectrum(n-1,local,spokes,default)
    return {t:sorted([original[i] for i in M]+[spokes[h][e]]) for t,(h,e,M) in rows.items()}
