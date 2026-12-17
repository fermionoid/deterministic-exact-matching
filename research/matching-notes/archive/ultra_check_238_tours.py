"""P successor. Q oriented as a word. d_i = 1 when incoming Q uses the outgoing P port."""
from itertools import permutations,product
def prime(q):
    n=len(q)
    for i in range(n):
        a=set()
        for k in range(1,n-1):
            a.add(q[(i+k-1)%n])
            if k>=2 and sum((x+1)%n not in a for x in a)==1:return False
    return True
def build(q,d):
    n=len(q)
    edges=[(i,(i+1)%n) for i in range(n)]+[(i,j) for i,j in zip(q,q[1:]+q[:1])]
    adj=[[[],[]] for i in range(n)]
    for e,(a,b) in enumerate(edges):
        x,y=(0,1) if e<n else (d>>a&1,1^(d>>b&1))
        adj[a][x].append((e,b,y))
        adj[b][y].append((e,a,x))
    cycles=[]
    for start in range(n):
        def rec(i,p,V,E):
            for e,j,y in adj[i][p]:
                if j==start and y==1:
                    cycles.append((E|1<<e,V))
                elif j>start and not (V>>j)&1:
                    rec(j,1-y,V|1<<j,E|1<<e)
        rec(start,0,1<<start,0)
    assert len(set(cycles))==len(cycles)
    return cycles
def weak(n,cycles):
    # After removing a proper cycle, check if the remaining edge set
    # partitions into simple cycles.
    by=[[] for i in range(2*n)]
    for c,_ in cycles:
        for i in range(2*n):
            if c>>i&1:by[i].append(c)
    def go(x):
        if not x:return True
        return any(c&x==c and go(x^c) for c in by[(x&-x).bit_length()-1])
    allE=(1<<(2*n))-1
    return not any(go(allE^c) for c,V in cycles if c.bit_count()<n)
def linear(n,cycles):
    # First P edge one, others zero. Check all proper cycles zero, all Hamilton cycles one.
    B={}
    for c,V in sorted(cycles):
        a=[(c>>(n+i))&1 for i in range(n)]+[(int(c.bit_count()==n)-(c&1))%3]
        while True:
            p=next((j for j in range(n) if a[j]),None)
            if p==None:
                if a[-1]:return
                break
            if a[p]==2:a=[(-i)%3 for i in a]
            if p not in B:
                B[p]=a
                break
            a=[(x-y)%3 for x,y in zip(a,B[p])]
    z=[0]*n
    for j in sorted(B,reverse=True):z[j]=(B[j][-1]-sum(z[i]*B[j][i] for i in range(n)))%3
    return z
def search(h):
    stats=[0]*4
    for q in permutations(range(1,h)):
        if q[0]>q[-1]:continue
        q=(0,)+q
        if not prime(q):continue
        stats[0]+=1
        for d in range(1<<h):
            stats[1]+=1
            cycles=build(q,d)
            if not weak(h,cycles):continue
            stats[2]+=1
            if stats[2]<=3:print('weak',h,q,d,len(cycles),flush=True)
            z=linear(h,cycles)
            if z:
                print('YES',h,q,d,z,cycles,flush=True);return True
    print(h,stats,flush=True)
if __name__=="__main__":
    for h in range(5,10):
        if search(h):break

