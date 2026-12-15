"""Round 49. Exhaust the projected slots and check a local F-side contraction."""
from itertools import combinations
from collections import Counter
def pair(a,b):return tuple(sorted((a,b)))
def match(V,E):
    if not V:
        yield frozenset()
        return
    a=min(V)
    for b in V-{a}:
        if pair(a,b) in E:
            for T in match(V-{a,b},E):yield T|{pair(a,b)}
def cut(S,E):return {e for e in E if len(S.intersection(e))==1}
def is_tree(W):
    def crosses(e,f):
        a,b=e
        c,d=f
        return (a<c<b) != (a<d<b)
    if not W:return True
    pairs=[(e,f) for e,f in combinations(W,2) if crosses(e,f)]
    if len(pairs)!=len(W)-1:return False
    T={min(W)}
    for _ in W:
        for e,f in pairs:
            if e in T or f in T:T.update([e,f])
    return T==W
def test_petersen():
    V=set(range(10))
    circle=set(range(8))
    D={pair(i,(i+1)%8) for i in circle}
    F={(8,9)}
    uv={(0,8),(4,8),(2,9),(6,9)}
    direct=D|{(1,5),(3,7)}
    via={pair(a,b) for a in (0,4) for b in (2,6)}
    E=direct|F|uv
    X={(i,i+1) for i in (0,2,4,6)}|F
    assert len(list(match(V,E)))==6
    five=[cut(set(S),E) for S in combinations(range(10),5) if 0 in S and cut(set(S),E) in list(match(V,E))]
    assert len(five)==6
    def proj(B,W):
        r=9
        x=Counter({e:(r-1)//2 for e in D})
        x.update({e:r for e in F})
        x.update(B)
        for e in W:
            if e in via:
                x[8,9]-=1
                for a in e:x[a,8 if a in (0,4) else 9]+=1
            else:x[e]+=1
        assert all(sum(x[e] for e in E if a in e)==r for a in V)
        def bit(C):
            t=sum(x[e] for e in C)-r*len(X&C)
            assert t%2==0
            return t//2%2
        assert len({bit(C) for C in five})==1
        return x,bit(five[0])
    hist=Counter()
    retain=0
    for m in range(0,9,2):
        for S in combinations(range(8),m):
            for B in match(circle-set(S),D):
                items=list(match(set(S),direct|via))
                for W in items:
                    x,t=proj(B,W)
                    if t:assert m==8
                    hist[m,is_tree(W),t]+=1
                    if m<8 or not is_tree(W):continue
                    assert t==1 and W&direct=={(1,5),(3,7)} and len(W&via)==2
                    for R in items:
                        y,u=proj(B,R)
                        if len(W-R)<=1:
                            assert x==y and t==u
                            retain+=1
                        if W&direct<=R:
                            assert len((R-(W&direct))&via)==2
    print('selected count, tree, bit -> row count',sorted(hist.items()),'retaining >=3:',retain)
def test_offcircle():
    # Circle 0..7. New path 0,8,9,10,11,4 alongside 26. Old pair 02 and 46.
    V=set(range(12))
    C=set(range(8))
    chain=[(0,8),(8,9),(9,10),(10,11),(4,11)]
    F={chain[1],chain[3]}
    E=set(combinations(range(8),2))|set(chain)
    old={(1,5),(3,7),(0,2),(4,6)}
    new={(1,5),(3,7),(0,4),(2,6)}
    assert is_tree(old)
    rows=list(match(V,E))
    assert len(rows)==120 and set().union(*rows)==E
    W={8,9,10}
    U={0,8,9,10,11}
    for S in [W,U]:
        assert all(len(M&cut(S,E))==1 for M in rows)
    assert not W&C and cut(W,E)=={chain[0],chain[3]}
    assert len(F&cut(W,E))==1
    r=9
    D={pair(i,(i+1)%8) for i in C}
    for M in (old,new):
        y=Counter({e:(r-1)//2 for e in D})
        y.update({e:r for e in F})
        y.update(M-{(0,4)})
        if (0,4) in M:
            y.subtract(F)
            y.update(chain[::2])
        assert y[1,5]==1 and all(sum(y[e] for e in E if a in e)==r for a in V)
        for k in (3,5,7,9):
            for T in combinations(range(1,12),k):
                assert sum(y[e] for e in cut(set(T),E))>=r
    print('off-circle instance: rows',len(rows),'tight shores',sorted(W),sorted(U),'path crosses W on',sorted(cut(W,E)))
if __name__=='__main__':
    test_petersen()
    test_offcircle()
