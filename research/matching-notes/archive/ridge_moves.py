"""Exploratory exchange graph for common ridges on two odd circles."""
from itertools import combinations, permutations
from random import Random
from collections import deque


def bits(w):
    while w:
        yield w & -w
        w &= w-1


def rtab(n,h):
    def parse(S):
        pos=[a for a in range(n) if S>>a&1]
        bad=[(a,b) for a,b in zip(pos,pos[1:]+[pos[0]+n]) if (b-a)%2==0]
        if len(bad)==1:
            a,b=bad[0]
            return ((1<<a)|(1<<(b%n)),
                    sum(1<<(j%n) for j in range(a+1,b,2)))
    return {S:parse(S) for S in
            (sum(1<<i for i in s) for s in combinations(range(n),h))
            if parse(S)}


def analyse(n,table,pi,mode):
    def maprow(S):
        return sum(1<<pi[i.bit_length()-1] for i in bits(S))
    data={}
    for S,(u,w) in table.items():
        T=maprow(S)
        if T in table:
            data[T]=(*table[T],maprow(u),maprow(w))
    success=[T for T,(a,x,b,y) in data.items() if a&b]
    marked=set(success)
    dist={}
    cs=[]
    full=(1<<n)-1
    rest=set(data)
    for v in success+list(data):
        if v not in rest:
            continue
        cnt=0
        D=0
        termin=0
        storage=[]
        rest.remove(v)
        stack=deque([v])
        while stack:
            t=stack.popleft()
            storage.append(t)
            cnt+=1
            if t in marked:
                termin+=1
            a,x,b,y=data[t]
            # Explore all transitions where we remove a marked endpoint
            # and place it in the opposite gap (also add reverse edges).
            if mode=="pivot":
                nb=(t^i^j for i1,j1 in ((a,y),(b,x)) for i in bits(i1) for j in bits(j1))
            elif mode=="johnson":
                nb=(t^i^j for i in bits(t) for j in bits(full^t))
            elif mode=="endpoint":
                nb=(t^i^j for i in bits(a|b) for j in bits(full^t))
            for z in nb:
                if z in rest:
                    rest.remove(z)
                    stack.append(z)
        cs.append((cnt,termin,storage[0]))
    return sorted(cs),len(data),len(success)


def trial(n,k,mode,rounds):
    rng=Random(n+k)
    table=rtab(n,k+1)
    print('level',n,k,len(table),mode,flush=True)
    pmax=0
    for i in range(rounds):
        pi=tuple(rng.sample(range(n),n))
        cs,t,u=analyse(n,table,pi,mode)
        if len(cs)>pmax and u:
            pmax=len(cs)
            if pmax>1:
                print('many',pi,t,u,cs[:8],flush=True)
        if u and any(b==0 for a,b,v in cs):
            print('dead',pi,t,u,cs[:8],flush=True)
            return
    print("end",pmax,flush=True)


if __name__=="__main__":
    for mode in ("johnson","pivot"):
        for n,k in ((7,3),(9,3),(9,5),(11,5),(11,7),(13,5),(13,7),(13,9),
                     (15,5),(15,7),(15,9),(15,11),(17,9),(17,13)):
            trial(n,k,mode,200 if n<=13 else 25)
