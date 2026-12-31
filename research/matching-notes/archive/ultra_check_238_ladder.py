"""Exact frontier transition for the family Q = 0,2,4,1,5,7,...,h-1,3,6,8,...,h-2."""
from collections import defaultdict
from itertools import combinations
from functools import lru_cache
# state has a triple of path port pairs, inequalities on their indices,
# and a count of completed circles capped at three.
empty=(),(),0
def update(state,links,cross,output):
    paths,ineq,count=state
    parent={}
    def root(i):
        parent.setdefault(i,i)
        while parent[i]!=i:i=parent[i]
        return i
    for u,v in (*paths,*links):
        parent[root(u)]=root(v)
    require=[(paths[i][0],paths[j][0]) for i,j in ineq]+cross
    if any(root(u)==root(v) for u,v in require):return None
    S=defaultdict(list)
    for i,v in enumerate(output):S[root(v)].append(i)
    assert all(len(i)==2 for i in S.values())
    labels={v:i for i,v in enumerate(S)}
    rel=set()
    for u,v in require:
        x,y=root(u),root(v)
        if x in S and y in S:
            rel.add(tuple(sorted((labels[x],labels[y]))))
    done=len({root(i) for i in parent})-len(S)
    return tuple(map(tuple,S.values())),tuple(sorted(rel)),min(3,count+done)

def initial(d=7):
    # Relative order of symbols 0..5. Q's remaining four edge stubs are dangling.
    P=[10,11,12,13,14,15,16]
    # Q in/out at 0,1,2,3,4,5. Arcs 20=0->2,21=2->4,22=4->1,23=1->5.
    Q=[(24,20),(22,23),(20,21),(25,26),(21,22),(23,27)]
    M={}
    for w in range(64):
        links=[]
        diff=[]
        for i in range(6):
            a,b=P[i:i+2]
            c,e=Q[i]
            if w>>i&1:
                if d>>i&1:links.extend([(a,c),(b,e)])
                else:links.extend([(a,e),(b,c)])
            else:links.extend([(a,b),(c,e)])
            diff.append((links[-1][0],links[-2][0]))
        x=update(empty,links,diff,[10,25,24,16,26,27])
        if x is not None:M[x]=min(M.get(x,100),w.bit_count())
    return M
@lru_cache(None)
def one(state,w,d=1):
    # A,B,C fixed. D,E arrive here. F arrives next. New P,Q outputs are 6,7.
    if w==0:L=[(3,6),(4,7)]
    elif d:L=[(3,4),(6,7)]
    else:L=[(3,7),(4,6)]
    return update(state,L,[(L[0][0],L[1][0])],[0,1,2,6,5,7])
@lru_cache(None)
def good(state):
    x=update(state,[(3,0),(4,2),(5,1)],[],[])
    return x is not None and x[2]>=3
def move(A,d=1):
    B={}
    for state,val in A.items():
        for w in (0,1):
            t=one(state,w,d)
            if t is not None:B[t]=min(B.get(t,10**9),val+w)
    return B
def answer(A):return min((v for t,v in A.items() if good(t)),default=None)

def certificate():
    A=initial()
    for h in range(8,17,2):
        A=move(move(A))
        assert answer(A)==h//2+1
        print(h,len(A),answer(A))
    V=list(A)
    B=move(move(A))
    assert set(B)==set(A) and len(A)==15
    T={i:[] for i in range(15)}
    for i,t in enumerate(V):
        for z in (0,1):
            u=one(t,z)
            if u is None:continue
            for w in (0,1):
                b=one(u,w)
                if b is not None:T[i].append((V.index(b),z,w))
    live={i for i,t in enumerate(V) if good(t)}
    print("accepting",sorted(live))
    while True:
        X=live|{i for i,jobs in T.items() if any(j in live for j,z,w in jobs)}
        if X==live:break
        live=X
    print("can reach acceptance",sorted(live))
    assert live==set(range(5,11))
    for i,t in enumerate(V):
        assert i not in live or (B[t]==A[t]+1 and t[2]==3)
        print(i,t,A[t],T[i])
    gain={i:[] for i in live}
    for i in sorted(live):
        start=V[i][:2]+(0,)
        for j,z,w in T[i]:
            if j not in live:continue
            delta=one(one(start,z),w)[2]
            gain[i].append((j,delta))
            print(i,z,w,"=>",j,"closed",delta)
    assert min(a+b+c for i in live for j,a in gain[i] for k,b in gain[j] for l,c in gain[k])==2
    # Tail is a concatenation of triples of steps and a suffix.
    assert min(a+b for i in live for j,a in gain[i] for k,b in gain[j])>=1
if __name__=="__main__":certificate()

def all_orientations():
    # Universal check for this family only. Keep the inclusion-minimal sets
    # of reachable states among all port assignments processed so far.
    def minimal(items):
        ans=[]
        for x in sorted(items,key=len):
            if not any(y<=x for y in ans):ans.append(x)
        return frozenset(ans)
    def advance(items):
        return minimal({frozenset(y for x in A for w in (0,1) if (y:=one(x,w,d)) is not None)
                        for A in items for d in (0,1)})
    A=minimal({frozenset(initial(d)) for d in range(64)})
    for h in range(6,21,2):
        print("width",h,len(A))
        assert all(any(good(t) for t in S) for S in A)
        B=advance(advance(A))
        if h==20:assert A==B
        A=B
if __name__=="__main__":all_orientations()
