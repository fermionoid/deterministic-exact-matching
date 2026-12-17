"""Test all 18*18*6 two-copy joins and all three Hamiltonian circle choices."""
from ultra_check_35_test import pm,gp,witness,cut,solve
from itertools import permutations,combinations
from collections import Counter

def all_groups(E,C):
    H=witness(E,C)[0]
    chord=[tuple(sorted(H.index(x) for x in E[j])) for j in sorted(C)]
    V,counts,_=solve(chord)
    V=set(V)
    assert counts=={4:8,6:2} and not cut(chord)
    def get(R,parts):
        if not R:
            if parts==0:yield []
            return
        if parts<1:return
        for S in sorted(V):
            if R&S==S and R&-R&S:
                for rest in get(R^S,parts-1):
                    yield [{j for i,j in enumerate(sorted(C)) if S>>i&1}]+rest
    return next(get((1<<len(C))-1,4))

def main():
    E=gp()
    P=pm(E)
    A,B=next((A,B) for A,B in combinations(P,2) if not A&B)
    C=frozenset(range(27))-A-B
    cols=[A,B,C]
    color={i:j for j,T in enumerate(cols) for i in T}
    groups=[all_groups(E,Q) for Q in cols]
    at=[[i for i,e in enumerate(E) if v in e] for v in range(18)]
    checks=Counter()
    for a in range(18):
        for b in range(18):
            for chosen in permutations(at[b]):
                pair=dict(zip(at[a],chosen))
                toleft={color[j]:color[i] for i,j in pair.items()}
                U=[(x,y) for x,y in E]
                for i,j in pair.items():
                    U[i]=(sum(E[i])-a,18+sum(E[j])-b)
                rest=[j for j in range(27) if j not in chosen]
                U.extend((x+18,y+18) for j in rest for x,y in [E[j]])
                verts=[v for v in range(36) if v not in (a,18+b)]
                rel={v:i for i,v in enumerate(verts)}
                F=[(rel[x],rel[y]) for x,y in U]
                for c,T in enumerate(cols):
                    inside={27+i for i,j in enumerate(rest) if toleft[color[j]]==c}
                    Z=T|inside
                    H=witness(F,Z)[0]
                    assert len(H)==34
                    left=set(rel[v] for v in range(18) if v!=a)
                    crossing=T&pair.keys()
                    assert len(crossing)==1
                    assert sum((x in left)!=(y in left) for x,y in F)==3
                    assert sum((H[i] in left)!=(H[(i+1)%34] in left) for i in range(34))==2
                    parts=[S|inside if S&crossing else S for S in groups[c]]
                    assert len(parts)==4 and sum(map(len,parts))==len(Z)==17 and set.union(*parts)==Z
                    for group in parts:
                        signs=sorted(H.index(v) for j in group for v in F[j])
                        assert all((x-y)%2 for x,y in zip(signs,signs[1:]+signs[:1]))
                    checks['verified four-way lifts']+=1
                checks['joins']+=1
    print(dict(checks))

if __name__=='__main__':main()
