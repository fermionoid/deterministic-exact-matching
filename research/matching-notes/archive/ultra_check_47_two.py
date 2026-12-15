"""Two candidates, integer verification. Keep indices of the 29-edge parent."""
from ultra_check_47_certificate import E,L,total,plus,dot,cuts
from collections import Counter
def list_matchings(skip):
    adj=[[] for _ in range(18)]
    for j,(a,b) in enumerate(E):
        if j in skip:continue
        adj[a].append((j,b));adj[b].append((j,a))
    def rec(U):
        if not U:yield ();return
        x=min(U)
        for j,y in adj[x]:
            if y in U:
                for z in rec(U-{x,y}):yield tuple(sorted((j,)+z))
    return sorted(rec(set(range(18))))
def check():
    skip={25,28}
    assert all(sum(i in e for j,e in enumerate(E) if j not in skip)==3 for i in range(18))
    P=list_matchings(set())
    I=[i for i,q in enumerate(P) if not set(q)&skip]
    assert len(I)==22 and list_matchings(skip)==[P[i] for i in I]
    w=[int(j in [0,3,21,22])-int(j in [1,2])+3*int(j==20) for j in range(29)]
    la=[int(j in L) for j in range(29)]
    def val(x):return (dot(x,w),dot(x,la)%2)
    price={i:val(total(P,[i])) for i in I}
    print('all 22 indices',I,'cost and tag',sorted(Counter(price.values()).items()))
    g=min(c for c,p in price.values() if p)
    assert g==4 and all(c>=0 for c,p in price.values())
    assert price[10]==(4,1)
    F=[i for i in I if price[i][0]==0]
    assert set(range(29))-skip-set(j for i in F for j in P[i])=={20}
    print('zero face',F)
    T=[0,6,16,18,25,36];U=[0,7,16,20,27,37]
    for J,rep in [(T,[0,10,16,25]),(U,[0,10,17,27])]:
        assert set(J+rep+[2])<=set(I)
        z=total(P,J)
        assert all(y%2==0 for y in z)
        b=[y//2 for y in z]
        assert val(b)==(3,1)
        assert plus(b,total(P,[2]))==total(P,rep)
        assert all(sum(b[j] for j,e in enumerate(E) if x in e)==3 for x in range(18))
        print('half',J,'b',b)
    V=set(T+U)
    for a,b in [([7,16],[17,6]),([0,7,16,18,18],[2,6,13,20,21]),
                ([6,18,18,37],[10,20,21,32])]:
        assert set(a)<=V and set(b)<=set(I) and total(P,a)==total(P,b)
        V.update(b)
    assert {2,10,17}<=V
    assert {j for i in T+U for j in P[i]}==set(range(29))-skip
    for s in range(1,1<<18,2):
        if 3<=s.bit_count()<=15 and s.bit_count()%2:
            C=cuts({j for j in range(18) if s>>j&1})
            assert not all(len(C.intersection(P[t]))==1 for t in T+U)
    assert price[0]==price[16]==(0,0)
    D=set(P[0])^set(P[16])
    R=[0,14,4,3,2,16,10,17,6,8,5,15]
    cyc={frozenset((R[j-1],u)) for j,u in enumerate(R)}
    actual={frozenset(E[i]) for i in D}
    print('symmetric difference',D,actual)
    assert len(R)==len(set(R)) and actual==cyc
if __name__=='__main__':check()
