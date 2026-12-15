"""Check the distinction between changing the reference matching and keeping absolute weights."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
def check(B):
    X=3*B
    n=6+X
    adj=[[] for _ in range(n)]
    for i in range(3):
        adj[i].append((3+i,1))
        for j in range(i+1,3):adj[i].append((j,0))
        for j in range(B):adj[3+i].append((6+B*i+j,0))
    @lru_cache(None)
    def pm(V):
        if not V:return (1,0,0)
        bit=V&-V
        i=bit.bit_length()-1
        z=[0]*3
        for j,c in adj[i]:
            if V>>j&1:
                for w,x in enumerate(pm(V^bit^(1<<j))):z[(w+c)%3]+=x
        return tuple(z)
    literal=Counter()
    relative=Counter()
    for d in range(4):
        for removed in combinations(range(X+3),d):
            H=63
            F=3
            allowed=(1<<X)-1
            for i in removed:
                if i<3:
                    H^=(1<<i)|(1<<(i+3));F-=1
                else:allowed^=1<<(i-3)
            support=set()
            S=allowed
            while True:
                if not S.bit_count()%2:
                    z=pm(H|(S<<6))
                    support.update(w for w,x in enumerate(z) if x)
                if not S:break
                S=(S-1)&allowed
            if not d:assert support=={0,1} and pm(H)==(1,0,0)
            if support=={0}:literal[d]+=1
            if support=={F%3}:relative[d]+=1
    print("group size",B,"absolute",literal,"relative",relative)
    assert min(literal)==3 and min(relative)==2
for b in [2,3,4]:check(b)

