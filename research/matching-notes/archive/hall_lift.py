"""Hall's differences algorithm and a cyclic completion test."""
from operator import index

def hall(n,steps):
    n=index(n)
    steps=tuple(index(s)%n for s in steps)
    if n<1 or len(steps)!=n or sum(steps)%n:
        raise ValueError("n residues with zero sum required")
    # An entry in row a records a column plus a tag (index in the list of differences).
    row=[(a,a) for a in range(n)]
    loc=list(range(n))
    for r,s in enumerate(steps[:-1]):
        a,b=loc[r],loc[-1]
        u,v=row[a][0],row[b][0]
        row[a]=row[b]=None
        t=(u+v-a-b-s)%n
        C=(a+b+t)%n
        tag=r
        for _ in range(n):
            x=(C-v)%n
            old=row[x]
            row[x]=u,tag
            loc[tag]=x
            if old is None:
                y=a+b-x
                row[y]=v,n-1
                loc[-1]=y
                break
            w,tag=old
            u,v=v,w
        else:raise AssertionError
    assert sorted(x[0] for x in row)==list(range(n))
    assert all(row[x][1]==i and (row[x][0]-x)%n==steps[i] for i,x in enumerate(loc))
    return loc

def simple_test(n, k, extra):
    """Prerequisite: all default (+1) arcs. Return a certificate or None.
    None is only conclusive under a promise (e.g. every present step is full).
    """
    n=index(n);k=index(k)
    if n<=0 or not 0<=k<=n:raise ValueError
    E={1%n:set(range(n))}
    for u,v in extra:
        if not (0<=u<n and 0<=v<n):raise ValueError
        E.setdefault((v-u)%n,set()).add(u)
    H=[{0:(0,None)}]
    for i in range(k):
        W={}
        for s,X in E.items():
            for r,(a,_) in H[-1].items():
                t=(s+r)%n
                new=(a+n-len(X),s)
                if t not in W or new<W[t]:
                    W[t]=new
        H.append(W)
    if 0 not in H[-1] or H[-1][0][0]>=n:return None
    R=[];x=0
    for W in H[:0:-1]:
        a,s=W[x]
        R.append(s)
        x=(x-s)%n
    P=hall(n,R+[0]*(n-k))
    for t in range(n):
        if all((u+t)%n in E[s] for u,s in zip(P,R)):
            return [((u+t)%n,(u+t+s)%n) for u,s in zip(P,R)]
    raise AssertionError
