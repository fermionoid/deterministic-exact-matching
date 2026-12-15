"""Two alternatives for a Petersen edge using the same outside pair."""
from itertools import combinations
from cycle_span import pc,bits
from check_tree_cycle import all_pm

def test():
    E=[(i,(i+1)%5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]+[(i,i+5) for i in range(5)]
    E+=[(10,11),(0,10),(2,10),(1,11),(3,11)]
    P=[]
    for w,p,J in all_pm(12,[(a,b,int(i in (16,19)),int(i<5 or i in (16,17))) for i,(a,b) in enumerate(E)]):
        P.append((sum(1<<j for j in J),w,p))
        print(J,w,p)
    print('PM',len(P))
    print('E',list(enumerate(E)))
    assert all((i==11)==bool(p) for i,(m,w,p) in enumerate(P))
    assert P[2][1]==P[12][1]==1 and P[11][1]==2
    F=[0,1,3,4,7,8]
    for j in range(len(E)):
        def add(*args):return sum(P[i][0]>>j&1 for i in args)
        v=int(j<15)+3*int(j==15)
        assert add(*F)==2*v
        assert add(12,2,3)==add(0,6,10)
        assert v+add(10)==add(11,0,3,7)
    return E,P
if __name__=='__main__':test()
