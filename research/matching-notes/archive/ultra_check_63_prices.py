"""Rational instances for the protected threshold interval and preliminary splitting.
The generic verifier enumerates original prices, cuts, and completion PMs independently.
"""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
from random import Random

def pm(S,G):
    if not S:
        yield frozenset();return
    i=min(S)
    for j in S-{i}:
        if (i,j) in G:
            for m in pm(S-{i,j},G):yield m|{(i,j)}
V=frozenset(range(6));K=frozenset(combinations(V,2))
def cross(e,S):return (e[0] in S)!=(e[1] in S)
def inside(e,S):return all(i in S for i in e)
def scales(D):
    T=Q(1,10**21*D**4)
    return T,T*T/(100*D)
def example():
    T,h=scales(3); F=frozenset((0,1,2))
    for stage in [0,1]:
        if stage==0:
            G=K
            H=[Q(0)]*3+[Q(1)]*3
            w={e:Q(int(cross(e,F))) for e in G}
            S=set(range(3,6))
        else:
            # 0 negative, 1 and 3 positive. F induces a path with centre 1.
            G=K-{(0,2),(0,4),(0,5),(1,3)}
            H=[-Q(2),2+h,h,2+h,h,h]
            w={e:(Q(3,2) if e==(2,3) else h*cross(e,F)) for e in G}
            S={0,1,3}
        M=list(pm(V,G)); assert frozenset().union(*M)==G
        B=sum(H)-h
        assert 1<B<=3
        for e in G:
            i,j=e
            assert h*cross(e,F)<=w[e]<=H[i]+H[j]
        vals=[sum(w[e] for e in m) for m in M]
        assert max(vals)-min(vals)>1
        if stage==0:
            # H'=H, d'=d as in the exact optimality argument of the report.
            assert Q(3)>B and B==3-h
            assert 3*(1-h)+2*h==B
            assert 3*T<B
        else:
            P={1,3};N={0}
            assert not list(pm(F-{1},G))
            assert len(P&F)==len(N&F)
            assert all(not (i in N and j not in P) for i,j in G)
            # After splitting and absorbing the price at 0 and 2, the H-range
            # is still correctly separated and no positive odd-set price remains.
            Hp=H[:];Hp[1]+=h;Hp[0]-=h;Hp[2]-=h
            assert sum(Hp)==B
            for e in G:
                i,j=e
                assert h*((i in {0,2})-(i==1)+(j in {0,2})-(j==1))<=w[e]<=H[i]+H[j]
        print('example',stage,'pm',len(M),'width',max(vals)-min(vals),'D-B',3-B)

def test_crossing():
    # Complete graphs. All nonsingleton odd sets are factor-critical.
    # One optional negative point, so all its neighbours are positive.
    rng=Random(6335); count=Counter()
    odd=[frozenset(S) for k in [3,5] for S in combinations(V,k)]
    M=list(pm(V,K))
    for trial in range(50):
        D=3;T,h=scales(D)
        f0,f1=frozenset([0,1,2]),frozenset([1,2,3])
        Z=[(f0,h/5),(f1,h/5)]+[(F,h/10) for F in rng.sample([S for S in odd if S not in (f0,f1)],5)]
        d=[sum(a for F,a in Z if i in F) for i in V]
        H=[Q(4,5),Q(4,5)]+[T*Q(5,2)+h*rng.choice([-3,-2,-1,0,1,2,3]) for j in range(4)]
        if trial%2:H[5]=-T*Q(5,2)+6*h
        def budget(S):
            return sum(H[i] for i in S)-sum(a for F,a in Z if len(S&F)%2)
        B=budget(V)
        assert 1<B<D and max(d)<=h
        for e in K:assert H[e[0]]+H[e[1]]>=sum(a for F,a in Z if cross(e,F))
        def choices(t):
            for mask in range(64):
                S=frozenset(i for i in V if mask>>i&1)
                if any((abs(H[i])>t+2*h and i not in S) or
                       (abs(H[i])<=t-2*h and i in S) for i in V):continue
                N={i for i in S if H[i]<0};P=S-N
                if any(V-{i}-P for i in N):continue
                yield len(P)-len(N),S,P
        ends=sorted({2*T,3*T}|{a for i in V for a in (abs(H[i])-2*h, abs(H[i])+2*h) if 2*T<a<3*T})
        vals=[]
        for l,r in zip(ends,ends[1:]):
            t=(l+r)/2; closed=list(choices(t))
            if not closed:continue
            vals.append(min(v[0] for v in closed))
            for E,S,P in closed:
                for m in M:
                    fixed={e for e in m if cross(e,S) or inside(e,P)}
                    Q0={v for e in fixed for v in e if v not in S}
                    Hi=S-{v for e in fixed for v in e}
                    Lo=V-S-Q0
                    assert E==len(fixed)+sum(inside(e,P) for e in fixed)
                    assert budget(S|Q0)>=4*T-6*h*B/T>=T
                    assert budget(Lo)<=B-T and budget(Lo)+budget(Hi)<=B
                    count['choices']+=1
        assert min(vals)<=B/T
        count['instances']+=1
    print('crossing prices',dict(count))
if __name__=='__main__':
    example();test_crossing()

