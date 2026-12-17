"""Boundary checks. Does not replace or edit the reviewed module."""
from collections import Counter
from itertools import combinations
from random import Random
from ultra_check_11_prefix import paper,all_rows,minima,row,Module,even,odd,prefixes


def limits():
    # The two distinct edges 0 and 5 have the same endpoints.
    E=[(i,(i+1)%5,0,int(i==2)) for i in range(5)]+[(0,1,1,1)]
    A=all_rows(5,E)
    C=paper.catalog(5,E)
    assert set(A)-set(C)=={(2,5)} and len(A)==7
    assert A[2,5]==(1,0,4) and A[0,2]==(0,1,4)
    assert [M for M in C if A[M][2]==4]==[(0,2)]
    assert set(sum(E[i][3] for i in m)%3 for m in C)=={0,1}
    assert sum(E[i][3] for i in [2,5])%3==2
    def vec(i,j):return row((i,j),len(E))
    assert vec(2,5)==[a+b-c for a,b,c in zip(vec(0,2),vec(3,5),vec(0,3))]
    assert odd(5,E,Counter(),True)
    F=E+[(5,v,0,0) for v in range(5)]
    even(6,F,5,Counter())
    print('missing exact residue & fixed hole',C,A[2,5])
    for extra in [0,1,1<<700]:
        E=[(0,1,0,0),(1,0,extra,1)]
        assert paper.apex(2,E,0,1)==(extra,[1])
        even(2,E,0,Counter())
    print('parallel spokes ok at equal and higher cost')


def rejected():
    def raises(exception,func,*args):
        try:
            func(*args)
        except exception as ex:
            return type(ex).__name__,str(ex)
        raise AssertionError('expected failure')
    bad=[(0,1,0,0),(1,2,0,0),(2,0,1,0)]
    assert raises(ValueError,paper.catalog,3,bad)
    assert raises(ValueError,paper.catalog,3,bad[:-1])
    assert raises(ValueError,paper.apex,4,bad+[(3,i,0,0) for i in range(3)],3,0)
    assert raises(ValueError,paper.apex,4,bad+[(3,i,0,0) for i in range(2)],3,1)
    T=[(0,1,0,0),(1,2,0,0),(2,0,0,0)]
    assert paper.catalog(3,T)==[(0,),(1,),(2,)]
    assert paper.apex(2,T[:1],0,0)==(0,[0])
    print('iterator catalog',raises(ValueError,paper.catalog,3,iter(T)))
    print('iterator apex',raises(TypeError,paper.apex,2,iter(T[:1]),0,0))
    print('triples',raises(ValueError,paper.catalog,3,[e[:3] for e in T]))


def changes():
    rng=Random(120793)
    st=Counter()
    for j in range(360):
        n=1+2*(j%7)
        E=[]
        if n>1:
            for u,v in [(i,(i+1)%n) for i in range(n)]+[rng.sample(range(n),2) for _ in range(n+2)]:
                w=rng.choice([0,-1,3,7,1<<280,-(1<<350)])
                if j%3==0:w=(w<<100)+(1<<len(E))
                p=0 if j%10==0 else rng.randrange(2)
                E.append((u,v,w,p))
        A=all_rows(n,E)
        h=minima(n,A)
        labels=[{p for w,p,t in A.values() if v==t and w==h[v]} for v in range(n)]
        # When both optimum parities occur, the increment is zero for
        # any reference selection. Otherwise the optimum label is forced.
        opt=min((w-h[v] for w,p,v in A.values() if (p^1) in labels[v]),default=None)
        ans=paper.least_change(n,E)
        if opt is None:
            assert ans is None
            st['none']+=1
        else:
            d,v,M,R=ans
            w,p,t=A[tuple(M)]
            assert A[tuple(R)]==(h[v],p^1,v)
            assert v==t and opt==d==w-h[v]
            st['zero' if d==0 else 'positive']+=1
    print('least_change',dict(st))


def nontrivial_lattice_test():
    # A common affine-lattice pitfall: the four even vertices of the 3-cube
    # affinely span the cube over Q, but not over Z. This is a tester control.
    L=Module(4)
    for r in [(1,0,0,0),(1,1,1,0),(1,0,1,1),(1,1,0,1)]:
        L.add(r)
    assert not L.contains([1,1,1,1])
    assert L.contains([2,2,2,2])
    L.add([1,1,0,0])
    assert L.contains([1,1,1,1])


def two_exits():
    # Slots 0..2 form S. Outgoing edges 6 and 9 use outer ends 3 and 6.
    # Outer completions (5,12),(13,14) tie at 2, while (15,16) costs 4.
    base=[(0,1,0),(1,2,0),(2,0,0),(3,4,1),(5,6,1),(7,8,1),
          (0,3,1),(0,4,1),(1,5,1),(1,6,1),(2,7,1),(2,8,1),
          (4,5,1),(4,8,1),(5,7,1),(4,7,2),(5,8,2)]
    rng=Random(36741)
    cnt=Counter()
    for k in range(60):
        extra=list(range(3,17))
        rng.shuffle(extra)
        ids=[0,1,2]+extra
        E=[(*base[i],rng.randrange(2)) for i in ids]
        A=all_rows(9,E)
        assert len(A)==40 and minima(9,A)==[3]*9
        C=set(paper.catalog(9,E))
        prefixes(9,E,A,C,Counter())
        D={tuple(sorted(ids[j] for j in M)) for M in C}
        assert (6,9,15,16) not in D
        pair=[M for M in D if 6 in M and 9 in M]
        assert len(pair)==1 and pair[0] in [(5,6,9,12),(6,9,13,14)]
        cnt[pair[0]]+=1
        u=tuple(sorted((set(pair[0])-{9})|{1}))
        assert u in D
        assert row((6,9,15,16),17)==[x+y-z for x,y,z in zip(
            row((1,6,15,16),17),row(pair[0],17),row(u,17))]
    print('two-exit tie choices',dict(cnt))


if __name__=='__main__':
    nontrivial_lattice_test()
    limits()
    rejected()
    changes()
    two_exits()
