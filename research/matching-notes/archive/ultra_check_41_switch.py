"""Finite checks of the diagram criterion and the six-terminal counting lemma."""
from itertools import combinations, product
from collections import Counter
from ultra_check_41_three import all_pairings

def crosses(e,f):
    x,y=e
    a,b=f
    return x<a<y<b or a<x<b<y

def tree(P):
    T=[set() for e in P]
    for i,j in combinations(range(len(P)),2):
        if crosses(P[i],P[j]):
            T[i].add(j)
            T[j].add(i)
    if sum(map(len,T))!=2*(len(P)-1): return None
    seen=set()
    work=[0]
    while work:
        i=work.pop()
        if i not in seen:
            seen.add(i)
            work.extend(T[i]-seen)
    return T if len(seen)==len(P) else None

def check(n):
    ntrees=ntests=nsucc=0
    for P in all_pairings(set(range(2*n))):
        T=tree(P)
        if T is None: continue
        ntrees+=1
        R=set()
        for i,A in enumerate(T):
            x,y=P[i]
            order=sorted(A,key=lambda j: next(z for z in P[j] if x<z<y))
            R.update(tuple(sorted(t)) for t in zip(order,order[2:]))
        assert len(R)==sum(len(A)==1 for A in T)-2
        roots=list(range(n))
        def root(v):
            while v!=roots[v]: v=roots[v]
            return v
        for i,j in sorted(R):
            assert root(i)!=root(j)
            roots[root(i)]=root(j)
        for i,j in combinations(range(n),2):
            ntests+=1
            good=[]
            for Q in all_pairings(set(P[i]+P[j])):
                if P[i] in Q: continue
                P2=tuple(e for k,e in enumerate(P) if k not in (i,j))+Q
                if tree(P2) is not None:
                    good.append(Q)
                    assert not crosses(*Q)
            assert len(good)==int((i,j) in R)
            nsucc+=len(good)
    print('n,trees,pairs,exceptions',n,ntrees,ntests,nsucc,flush=True)

def six():
    S=set(range(6))
    triple=[P for P in all_pairings(S) if tree(P) is not None]
    print('trees on six terminals',triple)
    assert len(triple)==3
    occ=Counter(e for P in triple for e in P)
    assert len(occ)==9 and set(occ.values())=={1}
    opposite=lambda s: abs(s[1]-s[0])==3
    assert all(sum(map(opposite,P))==1 for P in triple)
    survivors=[]
    for P in all_pairings(S):
        for k in range(3):
            pairs=list(product(*(e for i,e in enumerate(P) if i!=k)))
            if all(abs(a-b) not in (1,5) for a,b in pairs):
                assert sum(map(opposite,pairs))==2
                survivors.append((P,k,pairs))
    assert len(survivors)==3
    print('surviving two mixed paths and one monochromatic path',survivors)

if __name__=='__main__':
    six()
    for n in range(2,8):
        check(n)
