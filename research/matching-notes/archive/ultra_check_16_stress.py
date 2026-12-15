"""Common roots, preservation tests, and falsifiable stronger statements."""
from fractions import Fraction as F
from hole_pencil import Pencil, rank, system_of_reps
from ultra_check_16_oracle import Oracle, common, simple, qrank


def mul(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j]+=x*y
    return out


def pathrow(x,v):
    poly=[1]
    for i in range(len(x)//4):
        j=4*i+(0 if 2*i<v else 2)
        poly=mul(poly,x[j:j+2])
    return poly


class Trace(Pencil):
    def evaluate(self,x,required):
        P=super().evaluate(x,required)
        expected=[[0]*(self.N+1) for _ in self.V]
        for v in required:
            row=pathrow(x,v)
            if not simple(row):
                assert P is None
                return None
            expected[v]=row
        assert P==expected
        if len(required)==len(self.D):
            g=common(P)
            assert rank(P)==qrank(P)==self.N+2-len(g)
            if not self.records or len(g)<len(self.records[-1][0]):
                self.records.append((g,x.copy()))
        return P


def paired():
    for n in range(1,11):
        E=[(i,i+1,c) for i in range(2*n) for c in [0,1]]
        s=Trace(2*n+1,E)
        s.records=[]
        x,P=s.specialize()
        initial=[1]
        for i in range(1,n+1):
            initial=mul(initial,[1,2**i])
        assert s.records[0][0]==[F(a,initial[-1]) for a in initial]
        assert [len(g)-1 for g,y in s.records]==list(range(n,-1,-1))
        assert s.count['initial_defect']==s.count['improvements']==n
        assert len({i//4 for i,(u,v) in enumerate(zip(s.records[0][1],x)) if u!=v})==n
        C=s.combined(x,P)
        assert qrank(C)==2*n+1
        src=Oracle(2*n+1,E)
        assert src.coefficients(x)==C
        src.result(s.extract(x,system_of_reps(C)))
        print('paired',n,'defects',[len(g)-1 for g,y in s.records],
              'evaluations',s.count['evaluations'],flush=True)


def direct(n,E,x):
    src=Oracle(n,E)
    s=Pencil(n,E)
    P=s.evaluate(x,s.D)
    C=src.coefficients(x)
    expect=[row[:src.L+1] for row in C]
    assert all(simple(expect[v][min(src.costs[v])-s.a:max(src.costs[v])-s.a+1]) for v in src.D)
    assert P==expect
    g=common(P)
    assert rank(P)==qrank(P)==src.L+2-len(g)
    if len(g)==1:
        assert s.combined(x,P)==C and qrank(C)==2*src.L+1
        src.result(s.extract(x,system_of_reps(C)))
    return src,g,C


def exchange():
    E=[(0,3,1),(0,4,0),(0,4,1),(1,3,1),(1,4,0),(2,3,0),(2,3,1),(2,4,0),(2,4,1)]
    for j,target in enumerate([[F(1,2),1],[1,1],[1]]):
        x=[2+j,-1,2,2,-2,1,1,2,2]
        src,g,C=direct(5,E,x)
        assert g==target
        print('exchange',j,'p',[r[:3] for r in C[:3]],'gcd',g)


def simple_block():
    E=[]
    x=[]
    for i,(a,b,u,v,c) in enumerate([(0,1,2,3,1),(1,2,0,3,2),(2,3,0,1,3)]):
        E.extend([(a,i+4,0),(b,i+4,0),(u,i+4,1),(v,i+4,1)])
        x.extend([1,-1,c,-c])
    src,g,C=direct(7,E,x)
    assert g==[F(v,-6) for v in [1,2,-3,-6]]
    assert rank(C)==1 and src.D==set(range(4))
    print('simple K43',g,C[:4])
    src.result(Pencil(7,E).solve())


def cancellations():
    for E,col,v in [
        ([(0,2,0),(0,2,1),(0,3,0),(0,3,1),(0,4,0),(1,2,1),(1,3,0)],1,4),
        ([(0,2,0),(0,2,1),(0,3,1),(0,4,0),(0,4,1),(1,2,1),(1,3,0)],3,0)]:
        src,g,C=direct(5,E,[1]*len(E))
        assert len(g)==1 and src.columns[col]&(1<<v) and C[v][col]==0
        print('support cancellation',col,v,C)
    E=[(0,1,0),(2,3,0),(0,2,0),(1,3,0),(0,4,0)]
    s=Pencil(5,E)
    assert s.evaluate([1]*len(E),[4]) is None
    assert s.evaluate(s.fixture(4),[4]) is not None
    Oracle(5,E).result(s.solve())


def chain():
    E=[(0,3,0),(0,4,0),(1,2,1),(1,5,1),(2,3,1),(2,4,0),(5,6,0)]
    src=Oracle(7,E)
    assert src.ok and src.hall() and src.columns==[2,90,64,36,32]
    prev={frozenset(M) for v,t,M,w,L in src.terms if t==src.b}
    sizes=[len(prev)]
    for _ in range(src.L):
        prev={(frozenset(M)-{f})|{e} for v,t,M,w,L in src.terms if frozenset(M) in prev
              for e,j in L for f in M if j in src.pairs[f]}
        sizes.append(len(prev))
    assert sizes==[1,1,0]
    src.result(Pencil(7,E).solve())
    print('no chain',src.columns,sizes)
    E=[(0,1,1),(1,2,0)]
    src=Oracle(3,E)
    assert src.columns==[1,4,2]
    assert all(v==2 and enter==[(1,1)] for v,t,M,sg,enter in src.terms if t)
    assert all(v==0 for v,t,M,sg,enter in src.terms if not t)
    E=[(0,1,0),(1,2,0),(1,3,0),(3,4,0),(4,5,1),(5,6,0),(6,3,1)]
    src=Oracle(7,E)
    assert not src.ok and not src.hall() and src.level[1]==0
    try:
        Pencil(7,E)
    except ValueError:
        pass
    else:
        raise AssertionError('failed to reject')


if __name__=='__main__':
    exchange()
    simple_block()
    cancellations()
    chain()
    paired()
