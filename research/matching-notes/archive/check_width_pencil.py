"""Check rank for many interval families from a common numeric specialization."""
from collections import Counter
from itertools import product
from random import Random
from hole_pencil import Pencil,rank
from hole_width import minimum_shift
from check_hole_width import brute


def check(n,E,Ls,rng,ct):
    S=brute(n,E)
    inc=[[] for _ in S]
    for i,(u,v,c) in enumerate(E):
        if S[u]:inc[u].append((i,v,c))
        if S[v]:inc[v].append((i,u,c))
    F=Pencil(n,E)
    x,A=F.specialize()
    ct["instances"]+=1
    ct["repairs"]+=F.count["improvements"]
    for v in F.D:
        nz=[j+F.a for j,b in enumerate(A[v]) if b]
        assert set(nz)<=set(S[v]) and min(nz)==min(S[v]) and max(nz)==max(S[v])
    def rows(indices):
        return {(v,d):{j+F.a+d:y for j,y in enumerate(A[v]) if y} for v,d in indices}
    def measure(R):
        have=set().union(*(set(row) for row in R.values()))
        I=range(min(have),max(have)+1)
        return len(have),len(I),rank([[row.get(j,0) for j in I] for row in R.values()])
    for L in Ls:
        slots={(v,d) for v in F.D for d in L[v]}
        if not slots:continue
        actual={t+d for v,d in slots for t in S[v]}
        t,w,r=measure(rows(slots))
        p,k=minimum_shift(inc,L)
        assert t<=len(actual)<=w and r+k>=w
        ct["lists"]+=1
        ct["missed"]+=len(actual)-t
        ct["gaps"]+=w-len(actual)
        ct["tight"]+=int(r+k==w and k>0)
        for P in (p,[rng.randint(-3,3) for _ in S]):
            J=set()
            for v in F.D:
                a=[P[i]+c for _,i,c in inc[v]]+list(L[v])
                b=[P[i]+c for _,i,c in inc[v]]+[d+1 for d in L[v]]
                J.update((v,d) for d in range(min(a),max(b)))
            assert slots<=J
            assert len(J)-len(slots)>=k
            if P==p:assert len(J)-len(slots)==k
            t1,w1,r1=measure(rows(J))
            assert r1==w1==t1
            ct["expanded"]+=1


def run():
    ct=Counter()
    rng=Random(95293)
    choices=[(),(0,),(1,),(0,1)]
    for n in (3,5,7,9,11,13,15):
        for i in range(30):
            E=[(a,b,rng.randrange(2)) for a in range(n) for b in range(a)
               if a-b==1 or rng.random()<min(.9,4/n)]
            if i%3==0:E.extend((x,y,1-c) for x,y,c in E.copy() if rng.random()<.15)
            if n==3:Ls=product(choices,repeat=n)
            else:Ls=([rng.choice(choices) for _ in range(n)] for _ in range(20))
            check(n,E,Ls,rng,ct)
    print(ct)
if __name__=="__main__":run()
