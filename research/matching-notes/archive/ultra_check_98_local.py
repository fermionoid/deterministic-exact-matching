"""Exact DAG prefix/suffix ranks over Q(X), for the 9-vertex obstruction.
Polynomials are sparse integral sums of X-monomials. No specialization.
"""
from itertools import permutations,combinations,product
from collections import Counter

# 0,1 are sources, 7,8 sinks.
arcs=[(0,2,1),(2,3,0),(3,4,0),(4,5,0),(5,6,0),(6,7,1),
      (1,4,0),(4,8,0),(0,6,1),(2,7,1)]
traces=[(0,2,3,4,5,6,7),(1,4,8)]
adj=[[] for _ in range(9)]
ids={}
for i,(u,v,c) in enumerate(arcs):
    adj[u].append(v)
    ids[u,v]=i
def paths(s):
    yield (s,)
    for v in adj[s]:
        for tail in paths(v): yield (s,)+tail

def variables(w):
    return tuple(sorted(ids[u,v] for u,v in zip(w,w[1:])))
def red(w):
    return tuple(i for i in variables(w) if arcs[i][2])
def profiles(multi,reverse):
    out=[{} for _ in adj]
    for u in (range(9) if reverse else range(2)):
        for path in paths(u):
            v=path[-1]
            if reverse and v<7:continue
            target,source=(u,v) if reverse else (v,u)
            key=(source,red(path) if multi else len(red(path)))
            out[target].setdefault(key,[]).append(variables(path))
    return out

def minor(columns,keys):
    det=Counter()
    for perm in permutations(range(len(keys))):
        sign=(-1)**sum(a>b for a,b in combinations(perm,2))
        factors=[col.get(keys[j],[]) for col,j in zip(columns,perm)]
        for terms in product(*factors):
            det[tuple(sorted(sum(terms,())))]+=sign
    return any(det.values())

def independent(columns):
    rows=sorted(set().union(*[c.keys() for c in columns]))
    return any(minor(columns,k) for k in combinations(rows,len(columns)))

def marks(w,multi,hard):
    result={w[0],w[-1]}
    for reverse in (False,True):
        table=profiles(multi,reverse)
        order=w if reverse else w[::-1]
        basis=[]
        prev=None
        for u in order:
            start=(prev==None or arcs[ids[prev,u] if reverse else ids[u,prev]][2])
            if start:
                basis=[]
                result.add(u)
                if prev!=None:result.add(prev)
            if independent(basis+[table[u]]):
                basis.append(table[u])
                if not start:
                    result.add(prev)
                    if hard:result.add(u)
            prev=u
    return result

for multi,hard in product((False,True),repeat=2):
    m,n=[marks(w,multi,hard) for w in traces]
    print("multivariate",multi,"extra",hard,"marks",sorted(m),sorted(n))
    assert bool(m&n)==multi
solutions=[]
for p,q in product(paths(0),paths(1)):
    if {p[-1],q[-1]}!={7,8} or set(p)&set(q):continue
    solutions.append((p,q,red(p)+red(q)))
original=red(traces[0])+red(traces[1])
print("chosen",original,"all linkages",solutions)
assert len(solutions)==2 and all(len(s)==2 and s!=original for _,_,s in solutions)

