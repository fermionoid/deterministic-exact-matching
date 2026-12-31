"""Boundary arcs that skip a block must keep their Boolean status.
Random check against full simple-path enumeration + a four-vertex obstruction.
"""
from itertools import combinations
from random import Random
from ultra_check_101_cycles import paths
R=Random(10104)

def sub(S):
    return [frozenset(W) for i in range(len(S)+1) for W in combinations(S,i)]
def dp(B,E,match_skip=True):
    # Each block is induced, implicit private ports for incidences
    states={(frozenset(),0)}
    prev=set()
    for j,U in enumerate(B):
        active={e for e,(u,v,c) in enumerate(E) if u in prev|U and v not in prev|U}
        skip={e for e in active if E[e][0] in prev}
        A=[a for a in E if a[0] in U and a[1] in U]
        memo={}
        def local(I,O):
            X=[E[e][1] for e in I]
            Y=[E[e][0] for e in O]
            if j==0:return len(Y)==len(U) and set(Y)==U
            if j==len(B)-1:return len(X)==len(U) and set(X)==U
            if len(X)!=len(Y) or len(set(X))!=len(X) or len(set(Y))!=len(Y):return False
            return bool(paths(sum(map(len,B)),A,X,set(Y)))
        next_states=set()
        for H,f in states:
            for W in sub(active):
                if match_skip and H&skip!=W&skip:continue
                I=H-skip;O=W-skip
                if (I,O) not in memo:memo[I,O]=local(I,O)
                if memo[I,O]:next_states.add((W,f+sum(E[e][2] for e in O)))
        states=next_states
        prev|=U
    return {w for H,w in states}
def run():
    B=[{0},{1},{2},{3}]
    E=[(0,2,0),(0,3,1),(2,3,2)]
    assert paths(4,E,[0],{3})==dp(B,E)=={1,2}
    assert dp(B,E,False)=={0,1,2,3}
    print("four-vertex test",dp(B,E),dp(B,E,False))
    changed=0
    for trial in range(300):
        B=[{0,1},{2,3},{4,5},{6,7}]
        E=[(2,3,0),(3,2,0),(4,5,0),(5,4,0)]
        for _ in range(R.randrange(3,11)):
            i,j=sorted(R.sample(range(4),2))
            E.append((2*i+R.randrange(2),2*j+R.randrange(2),R.randrange(3)))
        fees=paths(8,E,[0,1],{6,7})
        assert fees==dp(B,E),(fees,dp(B,E),E)
        changed+=dp(B,E,False)!=fees
    print("graphs, errors after dropping skip agreement",300,changed)
if __name__=="__main__":
    run()

