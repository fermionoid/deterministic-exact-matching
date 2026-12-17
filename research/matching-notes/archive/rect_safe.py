from rectangles import *
from cycle_span import insert
def is_safe(L,s):
    n=sum(map(len,L))*2
    F=(1<<n)-1
    if F==s:return True
    # intervals where S starts at opposite parity to both ends of I.
    # detect a consecutive segment of the residual word of nonzero
    # imbalance all of whose colors are confined to the segment.
    left=[sum(1<<x for e in B for x in e)&~s for B in L]
    for a in bits(F^s):
        cur=0;w=0
        for j in range(n):
            v=(a+j)%n
            if s>>v&1:continue
            cur|=1<<v
            w+=1-2*(v&1)
            if w and all(not x&cur or not x&~cur for x in left):return False
    return True

def safe_search(L,details=False):
    v,g=reassign(L,True)
    if v is not None:return True
    F=(1<<len(g))-1
    G=sorted(set(sum(g,[])))
    S=[x for x in G if is_safe(L,x)]
    B={}
    for x in S:insert(B,x)
    ok=not insert(B,F)
    if details:print(len(G),len(S),len(B),ok,[list(bits(x)) for x in S])
    return ok

if __name__=='__main__':
    L=(((3, 13),), ((4, 11),), ((6, 10),), ((1, 5), (7, 9)), ((0, 2), (8, 12)))
    safe_search(L,True)
