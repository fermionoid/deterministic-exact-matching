"""A family with m=t(t+3), g=2t+1. Check the actual disk and unique minimum."""
from collections import deque
from ultra_check_136_examples import disk

def make(t):
    m=t*(t+3)
    def p(r,j):
        return 2*t+1-r if j==t+1 else m+1-j*j+j-r
    def n(r,j):
        return r if j==t+1 else m+1-j*j-j+r-1
    w=tuple(x for r in range(1,t+1)
            for x in [p(r,j) for j in range(t+1,r-1,-1)]+[-n(r,j) for j in range(r,t+2)])
    path=tuple(x for r in range(1,t+1) for x in (p(r,r),p(r,r+1)))+(t,)
    pairs={(n(r,r),p(r,r)) for r in range(1,t+1)}
    return w,path,pairs

def optimum(b):
    m=len(b)
    adj=[{} for _ in range(2)]
    for a,L in enumerate((tuple(range(1,m+1)),b)):
        for i,x in enumerate(L):
            adj[a][x]=L[max(i-1,0):i]+L[i+1:i+2]
    # Distances and counts of alternating walks. A sole shortest walk with no repeated
    # vertex certifies a unique shortest simple path. Check simplicity separately.
    target=(b[-1],1)
    todo=deque([target])
    D={target:1};num={target:1};succ={}
    while todo:
        z=todo.popleft()
        x,a=z
        for y in adj[1-a][x]:
            u=(y,1-a)
            if u not in D:
                D[u]=D[z]+1
                succ[u]=z
                todo.append(u)
                num[u]=0
            if D[u]==D[z]+1:num[u]+=num[z]
    q=(m,1)
    path=[q[0]]
    while q!=target:
        q=succ[q];path.append(q[0])
    return tuple(path),num[m,1]

def check(t):
    w,P,J=make(t)
    assert disk(w)
    b=tuple(map(abs,w))
    assert len(b)==t*(t+3)
    assert {(min(x,y),max(x,y)) for x,y in zip(b,b[1:]) if abs(x-y)==1}==J
    assert all(len(set(pair)&set(P))==1 for pair in J)
    assert len(P)==len(set(P))==2*t+1
    assert optimum(b)==(P,1)
    if t<=10:print(t,len(b),len(P),b if t==3 else '')

if __name__=='__main__':
    for t in range(2,33):check(t)
    print('checked t=2..32')

