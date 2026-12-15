"""Cyclic tests with the contacts ordered in two rows and one column.
Directly test the graph of matched input/output pairs by bipartite augmentation.
"""
from itertools import permutations
from collections import Counter

def check(rows,cols,detail=False):
    n=len(rows)
    ix=lambda i,j:i*n+j
    V=range(n*n)
    adj=[[u] for u in V]
    for i,row in enumerate(rows):
        for item in row:
            for a,b in zip(item,item[1:]):
                adj[ix(i,a)].append(ix(i,b))
    for j,col in enumerate(cols):
        for a,b in zip(col,col[1:]):
            adj[ix(a,j)].append(ix(b,j))
    def match(ins,outs):
        if len(ins)!=len(outs) or len(ins)!=3:
            return False
        rev=[None]*len(V)
        def aug(u):
            for w in adj[u]:
                if seen[w] or w in ins:
                    continue
                seen[w]=True
                if rev[w]==None or aug(rev[w]):
                    rev[w]=u
                    return True
            return False
        for u in V:
            if u not in outs:
                seen=[False]*len(V)
                if not aug(u):
                    return False
        return True
    resp=[]
    for i,row in enumerate(rows):
        for j,col in enumerate(cols):
            ok=match({ix(i,r[0]) for r in row}|{ix(col[0],j)},
                     {ix(i,r[-1]) for r in row}|{ix(col[-1],j)})
            if ok:
                resp.append((i,j))
        if not detail: break # cyclic symmetry only
    return resp

def cyclic(P,R,Z):
    n=len(Z)
    rows=[[[(i+x)%n for x in path] for path in (P,R)] for i in range(n)]
    cols=[[(j-y)%n for y in Z] for j in range(n)]
    return rows,cols

def search(n):
    count=Counter()
    for t in range(1,n//2+1):
        for tail in permutations(range(1,n)):
            word=(0,)+tail
            if any(tuple((x*a)%n for x in word)<word for a in range(2,n)
                    if len({(x*a)%n for x in word})==n):
                continue
            P,R=word[:t],word[t:]
            for Z in permutations(range(n)):
                resp=check(*cyclic(P,R,Z))
                count[len(resp)]+=1
                if not resp:
                    print("uniform",n,P,R,Z,count,flush=True)
                    return
    print("no result",n,count,flush=True)

if __name__=="__main__":
    rows=[[(0,1),(2,3)],[(0,2),(1,3)],[(1,0),(3,2)],[(2,0),(3,1)]]
    cols=[[0,1,3,2],[1,2,3,0],[0,3,2,1],[2,3,1,0]]
    assert check(rows,cols,True)==[]
    print("DAG example, sixteen failures",flush=True)
    for n in (3,4,5):
        search(n)

