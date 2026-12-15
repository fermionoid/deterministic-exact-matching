"""Check saturation caveat for the cited arXiv v1 Theorem 2.8(ii).
Not a counterexample to the reviewed theorem or to cited Theorem 2.5.
"""
from itertools import product
from ultra_check_12_graphs import Graph,ids,size
from ultra_check_12_petersen import E as P,cycle


def rank_mod3(rows,m):
    piv={}
    for r in rows:
        w=[r>>i&1 for i in range(m)]
        for i in range(m):
            if w[i]==0:continue
            if i not in piv:
                piv[i]=[(v*w[i])%3 for v in w]
                break
            w=[(a-w[i]*b)%3 for a,b in zip(w,piv[i])]
    return len(piv)


def test():
    # Petersen shore has vertices 1..9. Replace vertex 0 by K_{3,2}
    # with left set {0,10,11}, right set {12,13}.
    left=[0,10,11]
    inner=[e for e in P if 0 not in e]
    bridge=[(0,1),(10,4),(11,5)]
    E=inner+bridge+list(product(left,[12,13]))
    G=Graph(14,E)
    assert len(G.A)==12 and all(G.columns)
    cut=(1<<12)|(1<<13)|(1<<14)
    assert all(size(cut&M)==1 for M in G.A)
    F=(1<<15)-1
    A=sorted({M&F for M in G.A})
    B=sorted({M&~((1<<12)-1) for M in G.A})
    assert len(A)==len(B)==6
    assert rank_mod3(A,len(E))==6
    assert all(rank_mod3(B[:i]+B[i+1:],len(E))==5 for i in range(6))
    # Enumerate exact +/-1 relation with last coefficient -1; B[:-1] is a Z-basis.
    assert any(all(sum(c*((v>>j)&1) for c,v in zip(coeff+(-1,),B))==0
                   for j in range(len(E))) for coeff in product([-1,1],repeat=5))
    comps=[];chosen=[]
    for j in ids(cut):
        X=[u for u in A if u>>j&1]
        Y=[w for w in B[:-1] if w>>j&1]
        assert len(X)==2 and Y
        chosen.extend(u|Y[0] for u in X)
        comps.extend(u|Y[0] for u in X)
        comps.extend(X[0]|w for w in Y[1:])
    assert set(comps)<=set(G.A) and len(comps)==8 and len(chosen)==6
    assert rank_mod3(comps,len(E))==8
    twice=[sum(v>>j&1 for v in chosen) for j in range(len(E))]
    assert all(t%2==0 for t in twice)
    z=[t//2 for t in twice]
    assert z[:15]==[1]*15
    outer=cycle([0,1,2,3,4])
    marked=[i for i,e in enumerate(E) if e in outer or e==(10,4)]
    assert len(marked)==5
    assert all(sum(M>>j&1 for j in marked)%2==0 for M in G.A)
    assert sum(z[j] for j in marked)%2==1
    print('edges',E,'marked',marked,'z',z)
    print('chosen',[list(ids(v)) for v in chosen])
    print('nontrivial tight cut, two lattice bases, integral half sum outside lattice verified')


if __name__=='__main__':test()
