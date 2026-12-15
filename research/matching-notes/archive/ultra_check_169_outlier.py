"""Direct enumeration, physical edge labels, no libraries outside Python."""
from itertools import combinations

def graph(L):
    n=3*L+2
    adj=[{i} for i in range(n)]
    for i in range(3):adj[i].update(range(3))
    for j in range(L):
        a=1 if j==0 else 3*j+2
        b=0 if j==L-1 else 3*j+5
        for c in (3*j+3,3*j+4):
            adj[a].add(c)
            adj[c].add(b)
    return adj

def check(L):
    adj=graph(L)
    n=len(adj)
    # Place most constrained rows first, no use of the expected classification.
    pm=[]
    def solve(left,used,assigned):
        if not left:
            pm.append(tuple(assigned));return
        i=min(left,key=lambda i:len(adj[i]-used))
        for j in sorted(adj[i]-used):
            assigned[i]=j
            solve(left-{i},used|{j},assigned)
    solve(set(range(n)),set(),[-1]*n)
    assert len(pm)==6+2**(L+1)
    edges=[(i,j)for i in range(n)for j in sorted(adj[i])]
    incidence=[sum(1<<k for k,X in enumerate(pm) if X[i]==j)for i,j in edges]
    assert all(incidence) and all(v.bit_count()%2==0 for v in incidence)
    assert any((x&y).bit_count()%2 for x,y in combinations(incidence,2))
    def count(P,Q):
        index={j:i for i,j in enumerate(P)}
        turn=[index[j] for j in Q];seen=set();cycles=0
        for i in range(n):
            if i in seen: continue
            cycles+=int(turn[i]!=i)
            while i not in seen:
                seen.add(i)
                i=turn[i]
        return cycles
    identity=tuple(range(n))
    assert identity in pm
    spec=[max(count(P,Q) for Q in pm) for P in pm]
    assert spec[pm.index(identity)]==1 and max(spec)==L+1
    print("L=%d n=%d h=%d j=2 s(id)=1 histogram=%s"%(L,n,len(pm),{i:spec.count(i)for i in sorted(set(spec))}))

if __name__=="__main__":
    for L in range(1,8):check(L)

