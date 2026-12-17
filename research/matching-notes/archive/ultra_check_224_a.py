"""Independent checks of budget_assignment.md. Use Python >= 3.9 without -O."""
from fractions import Fraction as F
from random import Random
from collections import Counter
from math import ceil

def enumerate_pm(n,E):
    def visit(M,used):
        if len(M)==n:
            yield tuple(M)
            return
        for k,(i,j,x,y) in enumerate(E):
            if i==len(M) and j not in used:
                yield from visit(M+[k],used|{j})
    return list(visit([],set()))

def dot(v,M):
    return sum(v[e] for e in M)

def dual(n,E,w,M):
    # Normalize the given minimizer, then compute potentials by differences.
    rev={E[e][1]:i for i,e in enumerate(M)}
    p=[F(0)]*n
    for _ in range(n):
        for e,(i,j,_,_) in enumerate(E):
            b=rev[j]
            p[i]=min(p[i],p[b]+w[e]-w[M[b]])
    q=[w[M[rev[j]]]-p[rev[j]] for j in range(n)]
    slack=[w[e]-p[i]-q[j] for e,(i,j,_,_) in enumerate(E)]
    assert min(slack)>=0 and dot(slack,M)==0
    return p,q,slack

def random_lp():
    rng=Random(224)
    cnt=Counter()
    def rat():
        return F(rng.randint(-9,9),rng.randint(1,8))
    for case in range(1200):
        n=rng.randint(1,5)
        E=[]
        for i in range(n):
            for j in range(n):
                if i==j or rng.random()<0.45:
                    for _ in range(1+(rng.random()<0.12)):
                        E.append((i,j,rat(),rat()))
        P=enumerate_pm(n,E)
        if len(P)>40:
            continue
        x=[e[2] for e in E];y=[e[3] for e in E]
        X={M:dot(x,M) for M in P}
        G={M:dot(y,M) for M in P}
        R=max(G.values())-min(G.values())
        b=(rng.choice(list(X.values())) if case%2 else
           (min(X.values())+max(X.values()))/2)
        Fset=[M for M in P if X[M]<=b]
        p,q,a=dual(n,E,y,min(P,key=G.get))
        r,s,z=dual(n,E,[-h for h in y],max(P,key=G.get))
        H=[-x1-x2 for x1,x2 in zip(p+q,r+s)]
        w=[a1+a2 for a1,a2 in zip(a,z)]
        assert all(w[k]==H[i]+H[n+j] for k,(i,j,_,_) in enumerate(E))
        assert all(dot(w,M)==R for M in P)
        A={M:dot(a,M) for M in P}
        assert all(A[M]==G[M]-min(G.values()) for M in P)
        cnt['graphs']+=1
        if max(A.values())==max(A[M] for M in Fset):
            cnt['free optimum']+=1
            continue
        high=[M for M in P if X[M]>b]
        Y=max(A[M]+(b-X[M])*(A[N]-A[M])/(X[N]-X[M])
              for M in Fset for N in high)
        lam=max((A[N]-Y)/(X[N]-b) for N in high)
        assert lam>0
        face=[M for M in P if A[M]-lam*X[M]==Y-lam*b]
        U,V=min(face,key=X.get),max(face,key=X.get)
        assert X[U]<=b<=X[V]
        _,_,c=dual(n,E,[lam*i-j for i,j in zip(x,a)],U)
        for W in P:
            C=dot(c,W)
            assert C==Y-A[W]+lam*(X[W]-b)
            assert (A[W]+C<=Y)==(X[W]<=b)
            if W in Fset:
                assert C<=R
            if W in face:
                assert C==0
        cnt['positive lambda']+=1
        if b in [X[U],X[V]]:
            cnt['extreme equality']+=1
            continue
        # List each individual cycle switch, including parallel 2-cycles.
        rev={E[e][1]:i for i,e in enumerate(U)}
        T=list(U)
        while tuple(T)!=V:
            l=next(i for i in range(n) if T[i]!=V[i])
            while T[l]!=V[l]:
                T[l]=V[l]
                l=rev[E[V[l]][1]]
            assert tuple(T) in face
            if X[tuple(T)]==b:
                cnt['interior equality']+=1
        cnt['strict endpoints']+=1
    print(dict(cnt))

def ties():
    # Tiny residual parallel pairs after the large pair is pinned.
    t=F(1,10**9)
    R=1+2*t; tau=F(1,2); g=tau/10
    K=ceil(100*R/g); delta=g/(100*K)
    points=sorted({F(0),t,1%delta,delta})
    assert any(t<(u+v)/2<delta for u,v in zip(points,points[1:]))
    assert t<delta<1
    E=[(0,0,F(0),F(0)),(0,0,F(0),F(1))]
    E += [(u,u,c,c) for u in (1,2) for c in (F(0),t)]
    x=[e[2] for e in E];y=[e[3] for e in E]
    pp=enumerate_pm(3,E)
    assert max(dot(y,M) for M in pp)-min(dot(y,M) for M in pp)==R
    Q=[M for M in pp if M[0]==1]
    assert len(Q)==4 and all(dot(y,M)-dot(x,M)==1 for M in Q)
    lo=min(Q,key=lambda M:dot(x,M))
    hi=max(Q,key=lambda M:dot(x,M))
    assert dot(x,lo)<t<dot(x,hi)
    for i in (1,2):
        mid=list(lo);mid[i]=hi[i]
        assert tuple(mid) in Q and dot(x,mid)==t and dot(y,mid)==1+t
    print("ties", K, delta, "costs", 0,t,2*t)

def long_cycle():
    # Two PM phases on an 8,000,000 by 8,000,000 graph. Work by index
    # intervals and differences, without allocating one record per edge.
    s=8000000; R=s; tau=R//2; g=tau//10; K=100*R//g; delta=g//(100*K)
    assert g%(100*K)==0 and delta==2 and K==2000
    b=6000000; Y=b; j=Y-4*g
    assert 0<Y-tau and j==4400000
    # x,y can have arbitrary separate vertex shifts that leave reduced costs.
    # The extra edge L_0 R_j has reduced gain zero and cost h.
    # h=None denotes its absence.
    for h in (0,g-2,g-1,g,None):
        opts=[(0,0,j+1),(s,s,s-j)]
        if h is not None: opts.append((j+h,j,1))
        L=min(cost-profit+d for cost,profit,d in opts)
        assert L==(s-j if h is None else h+1)
        # p(L_i) drops to -L during the first L A steps, then rises at
        # the last L B steps. p(R_i)=p(L_{i+1}) before j, =p(L_i)
        # for i>=j. Handles the 0, g and no-chord thresholds exactly.
        assert L<=j and L<=s-j
        def left(i):return -min(i,L,s-i)
        def right(i):return left(i+1) if i<j else left(i)
        cuts=sorted({0,1,L-1,L,L+1,j-1,j,j+1,s-L-1,s-L,s-L+1,s-1,s})
        cuts=[i for i in cuts if 0<=i<=s]
        total=0
        for lo,hi in zip(cuts,cuts[1:]):
            for i in (lo,hi-1):
                assert left(i)-right(i)<=int(i<=j)
                assert left(i+1)-right(i)<=int(i>=j)
            assert left(lo)-right(lo)==left(hi-1)-right(hi-1)
            total+=(hi-lo)*(left(lo)-right(lo))
        assert total==L and left(0)-right(j)==L
        if h is not None: assert left(0)-right(j)<=h+1
        if L<g:
            assert j+h<=b and j>=Y-tau
        else:
            prefix=g//8
            assert min(left(prefix-1),right(prefix-1))-max(
                left(j+1-prefix),right(j+1-prefix))>g/2
            # For p on half-integer level -L/2+1/2 or -floor(L/2)+1/2,
            # exactly one A and one B edge cross. The chord crosses too.
            v=L//2
            assert 0<v<L
            assert left(v-1)>-v and right(v-1)==-v
            assert left(s-v+1)>-v and right(s-v)==-v
            assert min(v-1,s-(2*v-1))>=g//10
        print("chord",h,"L",L,"branch","stop" if L<g else "split")

    # Second dual for the no-chord instance. The N slack is large at
    # one edge outside the prefix. All B costs are attained by the dual.
    E=2*j+1-s
    def l2(i):
        if i<=j:return -i
        if i==j+1:return -j
        return i-s
    def r2(i):return l2(i+1)-int(i>=j)
    for i in (0,j-1,j,j+1,j+2,s-1):
        assert l2(i)-r2(i)==(1 if i<=j else -E if i==j+1 else 0)
    assert l2(0)-r2(j)==s-j+E and E>0
    assert j+1+E==2*(j+1)-(s-j)
    print("second optimal dual, E",E)

if __name__=="__main__":
    ties()
    random_lp()
    long_cycle()
