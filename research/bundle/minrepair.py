"""Minimum number of allowed entry changes for a nonsingular square matrix.

One numerical point over a supplied prime field. This optimizes
nonsingularity, not presence of a given red coefficient. See order-trap.md.
"""
from collections import defaultdict


def _echelon(matrix,p,columns):
    """Reduce chosen columns and carry an identity matrix along.

    Return positions of the independent columns and a left transform.
    """
    n=len(matrix)
    h=len(columns)
    aug=[[matrix[i][j]%p for j in columns]+[int(i==j) for j in range(n)]
         for i in range(n)]
    used=[]
    for j in range(h):
        r=len(used)
        a=next((i for i in range(r,n) if aug[i][j]),None)
        if a is None:
            continue
        aug[a],aug[r]=aug[r],aug[a]
        inv=pow(aug[r][j],-1,p)
        row=[v*inv%p for v in aug[r]]
        aug[r]=row
        for i in range(n):
            if i!=r and aug[i][j]:
                x=aug[i][j]
                aug[i]=[(v-x*y)%p for v,y in zip(aug[i],row)]
        used.append(columns[j])
    return used,[row[h:] for row in aug]


def _augment(matrix,allowed,p,current):
    """Shortest weighted matroid intersection path with a length tie breaker.

    A slot is a column. Its original column costs 0, each allowed coordinate
    vector costs 1. current maps occupied slots to None or a coordinate.
    """
    n=len(matrix)
    used=sorted(current)
    h=len(used)
    modified=[row.copy() for row in matrix]
    for j,e in current.items():
        if e is not None:
            for i in range(n):
                modified[i][j]=int(i==e)
    piv,L=_echelon(modified,p,used)
    if piv!=used:
        raise ArithmeticError("dependent selection")
    arcs=[{} for _ in range(n)]
    for j in range(n):
        def offer(choice,vector):
            cost=int(choice is not None)
            independent=any(vector[h:])
            if independent and (n not in arcs[j] or cost<arcs[j][n][0]):
                arcs[j][n]=(cost,choice)
            for k,u in enumerate(used):
                if u==j or (not independent and not vector[k]):
                    continue
                delta=cost-int(current[u] is not None)
                if u not in arcs[j] or delta<arcs[j][u][0]:
                    arcs[j][u]=(delta,choice)
        if j not in current or current[j] is not None:
            v=[sum(row[i]*matrix[i][j] for i in range(n))%p for row in L]
            offer(None,v)
        for i in allowed[j]:
            if current.get(j)!=i:
                offer(i,[row[i] for row in L])
    # Arcs from an occupied slot to a free slot can be omitted. Any such
    # detour has nonnegative cost by optimality and can be skipped.
    dist={j:(0,0) for j in range(n) if j not in current}
    before={}
    for _ in range(n):
        change=False
        for j in range(n):
            if j not in dist:
                continue
            value,length=dist[j]
            for k,(delta,e) in arcs[j].items():
                pair=value+delta,length+1
                if k not in dist or pair<dist[k]:
                    dist[k]=pair
                    before[k]=j,e
                    change=True
        if not change:
            break
    if n not in dist:
        return None
    nxt=current.copy()
    j=n
    while j in before:
        j,choice=before[j]
        nxt[j]=choice
    if len(nxt)!=h+1:
        raise ArithmeticError("bad augmentation")
    return nxt


def minimum_edit(matrix,positions,p):
    """Return None if impossible, otherwise a minimum list of (row,column).

    Increment every listed entry by one modulo p. The empty list is
    returned for a matrix that is already nonsingular.
    """
    n=len(matrix)
    if any(len(row)!=n for row in matrix):
        raise ValueError("square matrix required")
    allowed=defaultdict(set)
    for i,j in positions:
        if not (0<=i<n and 0<=j<n):
            raise ValueError("invalid position")
        allowed[j].add(i)
    allowed={j:sorted(allowed[j]) for j in range(n)}
    current={j:None for j in _echelon(matrix,p,list(range(n)))[0]}
    while len(current)<n:
        current=_augment(matrix,allowed,p,current)
        if current is None:
            return None
    updates=sorted((i,j) for j,i in current.items() if i is not None)
    changed=[row.copy() for row in matrix]
    for i,j in updates:
        changed[i][j]=(changed[i][j]+1)%p
    if len(_echelon(changed,p,list(range(n)))[0])!=n:
        raise ArithmeticError("failure of the simultaneous edit")
    return updates
