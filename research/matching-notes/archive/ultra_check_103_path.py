"""Exact arc-monomial path tests. No numerical specializations.
A forced edge in a DAG, then full terminal-pair path sums in one digraph.
"""
from collections import Counter

def power(n):return 1<<n
def construct(n,cyclic):
    # Arc fields are (tail,head,fee). IDs j and n+j give the free and paid choices.
    E=[(j,j+1,c) for c in (0,1) for j in range(n)]
    if cyclic:E.extend([(n,n+1,0),(n+1,n+2,1),(n+2,0,1)])
    return E

def pathpolys(E,s,t,k,force=None):
    terms=[Counter() for _ in range(k+1)]
    masks=set()
    def dfs(v,w,ids,points):
        if v==t and (force is None or force in ids):
            # Walks of cost <=k contributing to these queries must all be simple.
            assert len(set(points))==len(points)
            terms[w][tuple(sorted(ids))]+=1
            masks.add(frozenset(j for j in ids if E[j][2]))
        # Continue after a first visit to cover all truncated walks.
        for j,(u,z,c) in enumerate(E):
            if u==v and c+w<=k:
                dfs(z,w+c,ids+[j],points+[z])
    dfs(s,0,[],[s])
    return terms,masks

def check(n,cyclic):
    E=construct(n,cyclic)
    k=3 if cyclic else 1
    items=[]
    for i in range(n+1):
        if cyclic:r,paths=pathpolys(E,i+1,i,k)
        else:r,paths=pathpolys(E,0,n,k,i if i<n else None)
        assert all(not r[j] for j in range(k-1))
        # P has L in coordinate k-1 and -1 in coordinate k,
        # L=sum_j X_paid(j)/X_free(j); expand L*r[k-1] - r[k] exactly.
        prod=Counter()
        for mon,val in r[k-1].items():
            for j in range(n):
                # For an omitted slot the term contains a reciprocal free variable.
                term=list(mon)+[j+n]
                if j in term:term.remove(j)
                else:term.append(-1-j)
                prod[tuple(sorted(term))]+=val
        prod.subtract(r[k])
        prod={u:v for u,v in prod.items() if v}
        if i==n:
            assert not prod;continue
        assert len(prod)==1 and list(prod.values())==[1]
        support={t for t in next(iter(prod)) if t>=0 and E[t][2]}
        assert support==({i+n,2*n+1,2*n+2} if cyclic else {i+n})
        assert all(i+n not in path for path in paths)
        items.append((support,paths))
    # Every common paid-arc set, and every permitted same-path addition.
    positive=[i for i,e in enumerate(E) if e[2]]
    optimum=len(E)
    for code in range(power(len(positive))):
        C={j for l,j in enumerate(positive) if code>>l&1}
        good=all(any(A<=C|path for path in choices) for A,choices in items)
        assert good==all(n+i in C for i in range(n))
        if good:optimum=min(optimum,len(C))
    assert optimum==n
    return optimum

if __name__=="__main__":
    for cyclic in [False,True]:
        print("full pairs" if cyclic else "DAG through edge",
              [check(n,cyclic) for n in range(1,10)])

