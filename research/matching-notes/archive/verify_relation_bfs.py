"""Check §21's polynomial short-relation construction versus brute force."""
from itertools import combinations, combinations_with_replacement
from collections import deque
from verify_lifting import reduce_by


def short_relations(S, limit):
    """Deduplicated (first eligible length, relation) records."""
    if not S:
        return []
    bound = max(S)*limit
    val = {0:(0,(0,)*len(S))}
    queue = deque([0])
    result = {}
    while queue:
        x=queue.popleft()
        d,a=val[x]
        if d>=limit:
            continue
        for i,h in enumerate(S):
            for sign in (-1,1):
                y=x+h*sign
                if abs(y)>bound:
                    continue
                b=tuple(v+sign*(i==j) for j,v in enumerate(a))
                if y not in val:
                    val[y]=(d+1,b)
                    queue.append(y)
                e,c=val[y]
                row=tuple(v-w for v,w in zip(b,c))
                weight=d+1+e
                if weight<=limit and any(row):
                    result[row]=min(result.get(row,weight),weight)
    return sorted((weight,row) for row,weight in result.items())


def pivots(rows):
    ps={}
    for row in rows:
        x=reduce_by(row,ps)
        if any(x):
            k=next(i for i,z in enumerate(x) if z)
            ps[k]=x
    return ps


def check(S,limit):
    rows=short_relations(S,limit)
    for length in range(1,limit+1):
        oracle=set()
        for t in range(1,length+1):
            for seq in combinations_with_replacement(S+tuple(-h for h in S),t):
                if sum(seq)==0:
                    oracle.add(tuple(seq.count(h)-seq.count(-h) for h in S))
        a=pivots(oracle)
        b=pivots(row for weight,row in rows if weight<=length)
        assert len(a)==len(b) and not any(any(reduce_by(x,b)) for x in a.values())
    return limit


if __name__=="__main__":
    total=sum(check(S,7) for k in range(1,5) for S in combinations(range(1,10),k))
    print(total,"relation spaces checked over Q")
    # Large symbols with no short additive coincidences.
    for S in ((51,103,155,416),(179,271,521,619)):
        assert check(S,9)==9
