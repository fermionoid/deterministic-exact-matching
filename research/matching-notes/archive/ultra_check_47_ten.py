from ultra_check_47_common import *
from itertools import permutations
def enumerate_pairs():
    # Orbit BFS under transpositions, canonicalized by a fixed Petersen automorphism group.
    X=tuple(pet())
    pairs=list(combinations(range(5),2))
    def disjoint(i,j):return set(pairs[i]).isdisjoint(pairs[j])
    def find(L):
        if len(L)==10:return L
        j=len(L)
        for t in range(10):
            if t not in L and all(disjoint(t,u)==((i,j) in X) for i,u in enumerate(L)):
                r=find(L+[t])
                if r:return r
    L=find([])
    H=[]
    for g in permutations(range(5)):
        f=[L.index(pairs.index(tuple(sorted(g[t] for t in pairs[j])))) for j in L]
        H.append(f);assert relab(X,f)==X
    B=[X];seen={X}
    for Y in B:
        for i,j in combinations(range(10),2):
            f=list(range(10));f[i],f[j]=f[j],f[i]
            Z=relab(Y,f)
            if Z in seen:continue
            seen.update(relab(Z,h) for h in H);B.append(Z)
    assert len(seen)==30240
    return X,B
if __name__=='__main__':
    X,B=enumerate_pairs()
    print('orbits',len(B))
    s=Counter();t=Counter()
    for Y in B[1:]:
        E=sorted(set(X)|set(Y))
        V=trial(E,X,Y,s)
        if V:t[len(E)]+=1
    print(s,t)
