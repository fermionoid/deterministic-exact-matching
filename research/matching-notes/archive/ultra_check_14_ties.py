"""Try EVERY minimum/maximum pair for the sampled J, including ties.
The stronger endpoint test uses simultaneous entrance to all positive cycles.
"""
from random import Random
from itertools import product
from collections import Counter
from ultra_check_14_exhaust import near,active,check_witness,cost,paper


def exercise(n,E,st):
    V=frozenset(range(n))
    rows=near(n,E)
    if not rows or active(rows,E)!=V:return
    s=paper.Solver(n,E)
    st['covered']+=1
    for b,F in rows.items():
        A=min(cost(m,E) for m in F)
        B=max(cost(m,E) for m in F)
        if A==B:continue
        st['targets']+=1
        low=[m for m in F if cost(m,E)==A]
        high=[m for m in F if cost(m,E)==B]
        st['tied']+=int(len(low)*len(high)>1)
        for M,N in product(low,high):
            st['pairs']+=1
            shifts=s.interior(V,b,M,N)
            assert set(range(A+1,B))<=set(shifts)
            check_witness(shifts,E,V,b)
            diff=s.cycles(M,N)
            positive=[C for C in diff if cost(C&N,E)>cost(C&M,E)]
            assert positive
            st['zero']+=int(len(positive)<len(diff))
            st['multi']+=int(len(positive)>1)
            Y=M
            for C in positive:Y=Y^C
            assert cost(Y,E)==B
            i,path=s.entrance(V,M,positive)
            C=positive[i]
            st['prefix']+=int(len(path)>1)
            Z=[]
            for W in [M,Y]:
                seq=list(s.flip(V,W,C,path))
                assert seq[-1]==W^C and len(seq)>=2
                for q in seq[:-1]:
                    assert s.hole(V,q)!=b
                    assert q in rows[s.hole(V,q)]
                Z.append([cost(q,E) for q in seq[:-1]])
            assert A in Z[0] or B in Z[1],(E,M,N,Z)


if __name__=='__main__':
    st=Counter();r=Random(476312)
    for n in [5,7,9]:
        for _ in range(100):
            E=[(i,(i+1)%n,r.randrange(2)) for i in range(n)]
            E.extend((*r.sample(range(n),2),r.randrange(2)) for j in range(r.randrange(1,n+2)))
            r.shuffle(E)
            exercise(n,E,st)
    print(dict(st))
