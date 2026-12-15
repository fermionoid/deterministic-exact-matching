"""Small simultaneous k=1 obstruction, verified by direct edge-identified enumeration."""
from itertools import combinations
from ultra_check_33_pins import pins

E=[(2*i,2*i+1,0,0) for i in range(6)]
E+=[(2*i+1,(2*i+2)%12,12,int(i==5)) for i in range(6)]
E+=[(6,8,-54,0),(1,5,77,1),(2,10,-69,0),(4,6,-46,0),(9,11,89,0),
    (7,11,100,0),(4,7,15,0),(8,11,-5,0),(3,10,7,1),(0,5,11,0)]
V=set(range(12));X=set(range(6));Y=set(range(6,12))
first={6,7,8,9};second={6,9,10,11}

def enumerate_PM(U):
    if not U:
        yield set()
        return
    x=max(U)
    for j,(a,b,_,_) in enumerate(E):
        if x in (a,b) and a in U and b in U:
            for F in enumerate_PM(U-{a,b}):yield F|{j}

def weight(M):return sum(E[e][2] for e in M)
def bit(M):return sum(E[e][3] for e in M)%2
def key(M):return weight(M),sum(1<<i for i in M)

def verify():
    full=sorted(enumerate_PM(V),key=key)
    opposite=[M for M in full if bit(M)==1]
    assert full[0]==X and weight(X)<weight(full[1])
    assert opposite[0]==Y and weight(Y)<weight(opposite[1])
    assert set.union(*full)==set(range(len(E)))
    print('ordinary spectrum',[(weight(M),bit(M)) for M in full])
    rows=0;count=0
    for D in [()]+list(combinations(range(12),2)):
        A=sorted(enumerate_PM(V-set(D)),key=key)
        for M in A:
            if not (first<=M or second<=M):continue
            vals=[min(weight(Z) for Z in A if f in Z) for f in sorted(M)]
            assert max(vals)<weight(M)
            rows+=1
            print(D,sorted(M),weight(M),vals)
        for f in [None]+list(range(len(E))):
            options=[M for M in A if f is None or f in M]
            if not options:continue
            count+=1
            Z=options[0]
            assert not first<=Z and not second<=Z
            if D==(1,2) and f==9:
                assert Z==Y-{6} and weight(Z)<weight(options[1])
    assert rows==9 and count==958
    for k in [1,2]:
        result=pins(12,E,6,k)
        print('k',k,result[:3])
        assert len(result[2])==3-k
        if k==2:assert 63 in result[3]
    for M in combinations(sorted(Y),2):
        if min((F for F in full if set(M)<=F),key=key)==Y:
            print('two pins suffice',M);break
    else:raise AssertionError

if __name__=='__main__':verify()
