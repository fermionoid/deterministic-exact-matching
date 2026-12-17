"""A rank-one parity filter. Orientation self-test uses exponential backtracking.

costs are integers, equalities in F2. The difference constraints are integral
after scaling all original costs by n+1.
"""
from itertools import combinations
from paired_minors_search import Case


def options(case):
    """Enumerate duplicate center, two incident edges, and possible missed vertex."""
    for u,row in enumerate(case.incident):
        for e,f in combinations(row,2):
            pins = case.pins[e]|case.pins[f]
            if bin(pins).count('1')!=3:
                continue
            arcs = {}
            for v in range(case.n):
                if pins>>v&1:
                    continue
                opt = case.rec(case.full ^ pins ^ (1<<v))
                if opt:
                    arcs[v] = case.E[e][2]+case.E[f][2]+opt[0][0]
            if arcs:
                yield u,e,f,arcs


def closure(case,options,price,T):
    for u,e,f,arcs in options:
        if any(c+price[u]-price[v]<=T for v,c in arcs.items()):
            yield u,e,f


def discrepancy(case,transitions,labels):
    """An alternating xor walk of violated equalities, or one consistent split."""
    row=[[] for _ in case.E]
    for u,i,j in transitions:
        bit = ((labels>>i)&int(case.E[i][1]==u))^((labels>>j)&int(case.E[j][1]==u))
        row[i].append((j,bit,(u,i,j)))
        row[j].append((i,bit,(u,i,j)))
    value = [None]*len(row)
    prev = [None]*len(row)
    for root in range(len(row)):
        if value[root] is not None:
            continue
        queue = [root]
        value[root] = 0
        for i in queue:
            for j,bit,key in row[i]:
                if value[j] is None:
                    prev[j]=i,key
                    value[j]=value[i]^bit
                    queue.append(j)
                elif value[i]^value[j] != bit:
                    cycle={key}
                    for h in (i,j):
                        while prev[h] is not None:
                            h,k=prev[h]
                            cycle.symmetric_difference_update([k])
                    return cycle,None
    return None,value


def orient(case,labels,T,budget=10000):
    """Either (prices,orientation), False if impossible, or TimeoutError."""
    n=case.n
    table = {(u,i,j):arcs for u,i,j,arcs in options(case)}
    scale=n+1
    dec = {k:{v:scale*(c-T)-1 for v,c in arcs.items()} for k,arcs in table.items()}
    def apply(d,key):
        u=key[0]
        # enforce h[v]-h[u] <= scale*(D-T)-1 for all v at once
        g = d[u].copy()
        for v,a in dec[key].items():
            if g[v] is not None and g[v]<=a:
                continue
            for j,b in enumerate(d[v]):
                if b is not None and (g[j] is None or g[j]>a+b):
                    g[j]=a+b
        if g[u]<0:
            return None
        A=[r.copy() for r in d]
        for i,r in enumerate(A):
            if d[i][u] is not None:
                a=d[i][u]
                for j,b in enumerate(g):
                    if b is not None and (r[j] is None or r[j]>a+b):
                        r[j]=a+b
        return A
    seen=set()
    def run(d,chosen):
        if chosen in seen:
            return False
        seen.add(chosen)
        if len(seen)>budget:
            raise TimeoutError
        h=[min(r[j] for r in d if r[j] is not None) for j in range(n)]
        def violation(k):
            return any(h[v]-h[k[0]]>a for v,a in dec[k].items())
        blocked = [k for k in table if violation(k)]
        bad,val = discrepancy(case,blocked,labels)
        if not bad:
            return h,val
        remain = {}
        forced=[]
        for k in blocked:
            u=k[0]
            if any(d[v][u] is not None and a+d[v][u]<0 for v,a in dec[k].items()):
                forced.append(k)
            else:
                remain[k]=True
        if discrepancy(case,forced,labels)[0]:
            return False
        for k in sorted(bad):
            if k in remain:
                A=apply(d,k)
                if A is not None:
                    found = run(A,chosen|{k})
                    if found:
                        return found
        return False
    sol=run([[0 if i==j else None for i in range(n)] for j in range(n)],frozenset())
    if sol:
        h,val=sol
        for (u,i,j),arcs in dec.items():
            a=val[i]^((labels>>i)&int(case.E[i][1]==u))
            b=val[j]^((labels>>j)&int(case.E[j][1]==u))
            if a!=b:
                assert all(h[v]-h[u]<=w for v,w in arcs.items())
    return sol


def load_case_04():
    from ast import literal_eval
    from re import findall
    t=open("ultra_review_04.md").read().split("~~~")[1]
    E=[literal_eval(x) for x in findall(r'\(\d+,\d+,-?\d+\)',t)]
    return Case(20,E), sum(1<<i for i in [0,21,23,26])


if __name__=="__main__":
    g,s=load_case_04()
    for T in [-17,-16,-6,-2,-1,0,1]:
        try:
            print(T,orient(g,s,T))
        except TimeoutError:
            print(T,'unknown')
