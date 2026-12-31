"""Independent direct verification by physical matchings and exact layer propagation."""
from collections import defaultdict

import sys

def graph(word):
    N=len(word);m=N//2
    assert N==2*m and set(word)==set(range(m))
    pairs=[tuple(i for i,x in enumerate(word) if j==x) for j in range(m)]
    assert all(len(x)==2 for x in pairs)
    assert all(1<b-a<N-1 for a,b in pairs)
    D={u:v for a,b in pairs for u,v in [(a,b),(b,a)]}
    def components(c):
        left=set(range(N));ret=[]
        while left:
            x=min(left);comp=[]
            while x in left:
                comp.extend([x,D[x]])
                left.remove(x);left.remove(D[x])
                x=(((D[x]-c)%N)^1)+c;x%=N
            ret.append(len(comp))
        return ret
    print('simple bip ordered tours',True,all((a-b)%2 for a,b in pairs),
          sorted(pairs)==pairs,[components(i) for i in (0,1)])
    assert all((a-b)%2 for a,b in pairs) and all(components(i)==[N] for i in (0,1))
    return pairs,D

def truth(D,word):
    n=len(word);r=defaultdict(set)
    def dfs(rem,S):
        if not rem:
            r[S.bit_count()].add(S);return
        x=min(rem)
        for y in [(x+1)%n,(x-1)%n,D[x]]:
            if y in rem:dfs(rem-{x,y},S|(1<<word[x]) if y==D[x] else S)
    dfs(set(range(n)),0)
    return r

def keys(word,S):
    marked=[j for j,i in enumerate(word) if S>>i&1]
    assert marked
    gaps=list(zip(marked,marked[1:]+marked[:1]))
    odds=tuple((x,y) for x,y in gaps if (y-x)%2==0)
    if not odds:return [()]+gaps
    if len(odds)==2:return [odds]
    return []

def check(word,target,verbose=True):
    pairs,D=graph(word);n=len(word);m=n//2
    T=truth(D,word)
    print('target',target,sorted(T[target]))
    assert T[target]
    print('level,truth,generated,balanced,odd2,kept,kept below target')
    L={0};first=0
    for j in range(1,target+1):
        cand={s|1<<i for s in L for i in range(m) if not s>>i&1}
        reps={};nb=no=0
        for s in sorted(cand):
            K=keys(word,s)
            assert (s in T[j])==(len(K)>1)
            nb+=len(K)>1;no+=len(K)==1
            for key in K:reps.setdefault(key,s)
        if m==27 and target==22 and j==17:
            t=134209436
            print('17th comparison: candidate, keys, winners')
            for s in sorted(cand):
                if (s&t)==s and keys(word,s):
                    rows=keys(word,s)
                    print(s,rows,[reps[z] for z in rows])
                    assert len(rows)==1 and reps[rows[0]]<s
        L=set(reps.values())
        below=sorted(s for s in L if any(s&t==s for t in T[target]))
        if verbose:print(j,len(T[j]),len(cand),nb,no,len(L),len(below),below if len(below)<=8 else '')
        if T[j] and not nb and not first:first=j
    print('first missed',first)
    return first


first_order=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,1,12,3,14,15,0,13,16,17,10,18,19,20,21,16,22,23,8,22,18,24,17,14,25,11,20,25,23,21,4,7,26,5,6,19,2,9,24,26,15]
free_order=[15,12,2,3,0,5,6,7,8,6,9,10,11,1,7,13,22,0,16,4,17,18,13,21,14,2,21,16,19,22,10,20,5,17,20,14,18,15,12,23,4,24,3,19,23,11,1,8,24,9]
if __name__=='__main__':
    assert list(dict.fromkeys(first_order))==list(range(27))
    assert check(first_order,22)==22
    assert check(free_order,20)==20
