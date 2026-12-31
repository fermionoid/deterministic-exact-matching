"""Integer-only 18-vertex certificate. No imports of the search code."""
from collections import Counter
E=[(16,2),(2,3),(3,4),(4,14),(5,7),(6,8),(7,9),(8,5),(9,6),
   (15,5),(17,6),(2,7),(3,8),(4,9),(14,11),(15,12),(11,12),
   (16,1),(17,13),(1,13),(0,10),(11,1),(12,13),(0,14),(0,15),(14,15),
   (10,16),(10,17),(16,17)]
T=[{0,11,12,14,15},{1,10,13,16,17},{0,14,15},{10,16,17}]
L={12,21,22,24,26}
def visit(V):
    if not V:yield ();return
    x=max(V)
    for j,(a,b) in enumerate(E):
        if x in (a,b) and a in V and b in V:
            for M in visit(V-{a,b}):yield tuple(sorted(M+(j,)))
def cuts(S):return {j for j,(x,y) in enumerate(E) if (x in S)!=(y in S)}
def total(P,ids):return [sum(j in P[i] for i in ids) for j in range(len(E))]
def plus(b,c):return [u+v for u,v in zip(b,c)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def test():
    V=set(range(18))
    assert len(set(map(frozenset,E)))==29 and all(a!=b for a,b in E)
    P=sorted(visit(V))
    assert len(P)==len(set(P))==38
    w=[sum(k*(j in cuts(S)) for k,S in zip([1,1,2,2],T))-6*(0 in e) for j,e in enumerate(E)]
    la=[int(j in L) for j in range(29)]
    def value(b):
        d=dot(b,w)
        assert d%2==0
        return (d//2,dot(b,la)%2)
    rows=[total(P,[i]) for i in range(len(P))]
    v=[value(r) for r in rows];print('price and tag',sorted(Counter(v).items()))
    assert min(v)==(0,0) and min(c for c,p in v if p)==3
    F=[i for i,t in enumerate(v) if t==(0,0)]
    assert min(total(P,F))>0
    I=[0,6,16,20,27,36];J=[1,19,22]
    z=total(P,I)
    assert all(not t%2 for t in z)
    B=[t//2 for t in z]
    assert value(B)==(0,1)
    assert plus(B,rows[2])==total(P,[0,10,16,27])
    assert total(P,[16,1,19,19,22])==total(P,[2,14,20,21,23])
    assert total(P,[6,36,1,19,19,22])==total(P,[10,0,20,21,23,33])
    assert min(total(P,I+J))>0
    common=Counter()
    for t in range(1,1<<18,2):
        if not (3<=t.bit_count()<=15 and t.bit_count()%2):continue
        C=cuts({j for j in V if t>>j&1})
        R=tuple(i for i in J if all(len(C.intersection(P[l]))==1 for l in I+[i]))
        if R:common[R]+=1
    assert common[tuple(J)]==0
    print('common nontrivial tight cut counts by candidates',common)
    D=set(P[0])^set(P[6]);used={x for i in D for x in E[i]};seen={min(used)}
    for k in range(len(used)):
        for j in D:
            if seen.intersection(E[j]):seen.update(E[j])
    assert used==seen and D and all(sum(x in E[i] for i in D)==2 for x in used)
    print('X xor Z',sorted(D),'vertex count',len(used))
    print('2c',w,'B',B,'zero face',F)
    for j in J:
        b=plus(B,rows[j]);assert value(b)==(2,1)
        assert all(sum(b[i] for i,e in enumerate(E) if u in e)==4 for u in V)
        print('b',j,b,'zero edges',[i for i,x in enumerate(b) if not x])
        assert min(plus(b,total(P,[21,23])))>=1 and v[21]==v[23]==(0,0)
    for i in sorted(set(I+J+[2,10,21,23,11])):print(i,P[i],v[i])
if __name__=='__main__':test()
