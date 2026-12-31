"""Exact finite witness checks for the ten-vertex graph. Only Python stdlib."""
from itertools import combinations, permutations
from collections import Counter

n=5
E=[(i,(i+d)%n,int(d!=0),int(d==1)) for d in [0,1,-2] for i in range(n)]


def check():
    pm=Counter()
    defect={}
    for F in combinations(range(15),5):
        degrees=[0]*10
        c=p=0
        for e in F:
            i,j,w,b=E[e]
            c+=w;p^=b
            degrees[i]+=1;degrees[5+j]+=1
        if min(degrees)>0:
            pm[c,p]+=1
            if c<=4:print('perfect',F,c,p)
        if degrees.count(0)!=1:continue
        u=degrees.index(2)
        v=degrees.index(0)
        if u%5 not in F:continue
        e=next(e for e in F if e>=5 and u in (E[e][0],5+E[e][1]))
        key=u,v,e
        if key not in defect or c<defect[key][0]:defect[key]=(c,F)
    print('PM distribution',sorted(pm.items()))
    assert pm==Counter({(0,0):1,(3,0):5,(4,1):5,(5,0):1,(5,1):1})
    assert len(defect)==80
    table=[(1,2,3,2),(2,3,1,2)]
    for i in range(5):
        for r in (0,1):
            u=i+5*r
            for t,delta in enumerate([1,-2]):
                e=5*(t+1)+(i if not r else (i-delta)%5)
                seq=[]
                for d in range(1,5):
                    v=(i+(-d if r else d))%5+5*r
                    w,F=defect[u,v,e]
                    seq.append(w)
                assert seq==list(table[t])
    print('defect minima, both sides with reflected indices',table)
    # Verify formal integral certificates for each allowed pair of stars.
    # The letters z_i are q(i,i+1); q(i+2,i) equals -(z_i+z_(i+1)).
    # A missing diagonal implies z_i+z_(i+1)=0. Find a subset of these
    # equations whose sum equals sum(z_i), after excluding forced zeros.
    vertices=list(range(10))
    for U in combinations(vertices,2):
        def covered(i,j):return i%5 in U or 5+j%5 in U
        S=[i for i in range(5) if covered(i,i+1)]
        B=[i for i in range(5) if not covered(i+2,i)]
        assert any(all(sum(j in [i,(i+1)%5] for i in T)==1 for j in S)
                   for a in range(len(B)+1) for T in combinations(B,a))
    print('all 45 pairs of row or column stars verified by integer identities')


def original():
    stats=Counter()
    for perm in permutations(range(9)):
        c=s=0
        for i,j in enumerate(perm):
            a=i//3;b=j//3
            c+=int(a!=b)
            s^=int(abs(a-b)==2)
        stats[c,s]+=1
    print('K9x9',sorted(stats.items()))
    assert sorted((k,v) for k,v in stats.items() if k[0]<=3)==[((0,0),216),((2,0),5832),((3,1),11664)]


if __name__=='__main__':
    check()
    original()
