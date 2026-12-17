from itertools import combinations,product
from collections import Counter
def rect(a,b,flip):
    # Subtract a constant from each P row and Q column.
    ps=[[2*t for t in row] for row in product(range(1<<(b-1)),repeat=a)]
    qs=[[2*t for t in row] for row in product(range(1<<(a-1)),repeat=b)]
    out=Counter()
    ix=list(combinations(range(a),2))
    jx=list(combinations(range(b),2))
    def parities(t):
        return [sum((x>>i^x>>j)&1 for x in t) for i,j in jx]
    for p in ps:
        slots=[parities([p[u],p[v]]) for u,v in ix]
        for q in qs:
            ok=True
            for r,row in enumerate(slots):
                u,v=ix[r]
                def cost(z):
                    return (q[z]>>u^q[z]>>v)&1
                if any((row[s]+((-1)**flip)*(cost(i)+cost(j)))==2*(1-flip) for s,(i,j) in enumerate(jx)):
                    ok=False
                    break
            if ok:
                out[sum(map(bool,p)),sum(map(bool,q))]+=1
    print(a,b,flip,out)
for a,b in [(2,2),(2,3),(2,4),(3,3),(3,4)]:
    for flip in [0,1]:
        rect(a,b,flip)
