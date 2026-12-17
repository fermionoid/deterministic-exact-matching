"""Two exact implicit complete graphs satisfying the main hypotheses.
Exercise a nontrivial modulus change, first with and then without a
single anomalous physical edge. Only the edges that are used are listed.
"""
from fractions import Fraction as F

n=16000
N=2*n
r=n//2+1
L,K=1,4
s=K+L
M=5*s**3
T=M+2*s**2+2
B=T+2*s+2
assert min(r,n-r)>s+F(n*L,K)+(K+1)*T
assert N-1>=(2*s+2)*M
assert n>B+2


def pair(a,b):
    return min(a,b),max(a,b)


def test(anomaly):
    special=(0,10000) if anomaly else None
    def w(a,b):
        assert 0<=a<N and 0<=b<N and a!=b
        return int(a//n!=b//n or pair(a,b)==special)
    J=[a^1 for a in range(N)]
    def total():
        assert all(a!=b and J[b]==a for a,b in enumerate(J))
        return sum(w(a,b) for a,b in enumerate(J) if a<b)
    def force(a,b):
        u,v=J[a],J[b]
        if u==b:
            return
        assert len({a,b,u,v})==4
        J[a]=b; J[b]=a; J[u]=v; J[v]=u

    assert total()==0
    for i in range(0,8000,2):
        force(i,n+i)
    assert total()==8000
    # Two positive and two negative length-two circles, still measured
    # relative to this same X. Do not actually flip during table growth.
    def delta(a,b):
        return w(a,b)+w(J[a],J[b])-w(a,J[a])-w(b,J[b])
    I=set(range(-s,s+1))
    A={0}
    exceptional=set()
    for a,b in [(8000,n+8000),(0,1),(8002,n+8002),(2,3)]:
        d=delta(a,b)
        assert not exceptional.intersection({a,b,J[a],J[b]})
        exceptional.update({a,b,J[a],J[b]})
        R=A&I
        assert ({t+d for t in R}&I)-R
        A |= {t+d for t in A}
    assert A&I=={-4,-2,0,2,4} and r-total()==1
    assert delta(8006,n+8006)==2 and delta(4,5)==-2
    root=8004
    exceptional.update({root,J[root]})
    assert len(exceptional)==18
    # Complete graph: direct path root -> i, H_i = w(root,Ji) - w(root,Jroot).
    # Normalize p_i=H_Ji for i outside F, constant zero.
    for i in range(N):
        if i not in exceptional:
            assert w(root,i)-w(root,J[root])==i//n
    assert sum(i//n for i in range(N))%2==0 and r%2==1
    if not anomaly:
        print('NO: every residual is zero, desired residue 1, |F|',len(exceptional))
        return
    chosen=[special]
    for i,a in enumerate(sorted(exceptional-{0})):
        b=(a//n)*n+10002+2*i
        assert b not in exceptional and w(a,b)==0
        chosen.append((a,b))
    assert len(set(z for e in chosen for z in e))==2*len(chosen)
    fixed=set()
    for a,b in chosen:
        assert not fixed.intersection({a,J[a],b,J[b]})
        force(a,b)
        fixed.update((a,b))
        assert all(J[z] in fixed for z in fixed)
    assert all(J[a]==b for a,b in chosen)
    assert (r-total())%2==0
    print('restart weight',total(),'pinned',len(chosen))
    # Complete the run using unaffected homogeneous/crossing pairs.
    k=0
    while total()<r:
        a=12000+2*k
        assert delta(a,n+a)==2
        force(a,n+a)
        k+=1
    while total()>r:
        a=100+2*k
        assert delta(a,a+1)==-2
        force(a,a+1)
        k+=1
    assert total()==r and all(J[a]==b for a,b in chosen)
    print('YES: final weight',total(),'additional circles',k)


if __name__=='__main__':
    test(False)
    test(True)

