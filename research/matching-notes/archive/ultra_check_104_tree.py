"""Exact Laurent-monomial audit of both rank-one families.
Each arc ID is its own independent variable, with no numeric evaluation.
"""
from collections import defaultdict,Counter
from itertools import product

def check(k,principal,export=False):
    toll=k//2+1 if principal else 0
    h=k+1-toll
    assert h>=1
    leaves=[''.join(p) for p in product('01',repeat=h)]
    graph=defaultdict(list)
    costs={}
    def edge(u,v,c):
        x=len(costs);costs[x]=c
        graph[u].append((v,c,x))
        return x
    def up(p):return 'u',p
    def down(p):return 'd',p
    def sib(p):return p[:-1]+str(1-int(p[-1]))
    U,D,C={},{},{}
    for j in range(1,h+1):
        for word in product('01',repeat=j):
            p=''.join(word)
            U[p]=edge(up(p),up(p[:-1]),1)
            D[p]=edge(down(p[:-1]),down(p),0)
            C[p]=edge(up(p),down(sib(p)),0)
    gate={}
    for p in leaves:
        path=[down(p)]+[('gate',p,i) for i in range(toll-1)]+[up(p)]
        gate[p]=[edge(a,b,1) for a,b in zip(path,path[1:])] if principal else []
    # Derive the predicted column scale for each target and each cost.
    P={p:Counter(U[p[:m]] for m in range(1,h+1)) for p in leaves}
    B={}
    for p in leaves:
        for ell in range(h):
            v=p[:h-ell]
            w=sib(v)
            coef=Counter(U[w[:m]] for m in range(1,len(w)+1))
            coef.subtract([C[w]])
            coef.subtract(D[p[:m]] for m in range(len(v)+1,h+1))
            if principal:
                coef.subtract(gate[p])
                coef.subtract(P[p])
            B[p,ell+toll]=coef
    terminals={(up(i) if principal else down(i)):i for i in leaves}
    if export:return graph,costs,leaves,P,B
    total=0
    for p in leaves:
        got={}
        def visit(v,fee,ids):
            if v in terminals:
                q=terminals[v]
                assert q not in got,(p,q,fee,ids,got[q])
                got[q]=fee,ids
            for w,c,e in graph[v]:
                if fee+c<=k:
                    # The constructed graph has no free cycle or budget-feasible
                    # return. Still continue after reaching any terminal.
                    assert e not in ids
                    visit(w,fee+c,ids+[e])
        visit(up(p),0,[])
        assert set(got)==set(leaves)-({p} if not principal else set())
        total+=len(got)
        for q in leaves:
            if p==q:
                if principal:assert got[q]==(0,[])
                continue
            c,ids=got[q]
            z=Counter(ids)
            z.update(B[q,c])
            z.subtract(P[p])
            if principal:z.update(P[q])
            assert not any(z.values()),(p,q,c,z)
    print("principal" if principal else "auxiliary",k,h,len(leaves),len(costs),total)

if __name__=="__main__":
    for k in range(7):check(k,False)
    for k in range(1,12):check(k,True)

