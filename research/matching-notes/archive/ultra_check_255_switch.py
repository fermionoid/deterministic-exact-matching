"""Physical successor permutations and literal matching on the residual circle."""
from collections import Counter
from itertools import combinations, permutations

def cycles(q):
    seen=[0]*len(q)
    for x in range(len(q)):
        if not seen[x]:
            C=[]
            v=x
            while not seen[v]:
                seen[v]=1
                C.append(v)
                v=q[v]
            assert v==x
            yield C

def p1f(p):
    m=len(p)
    # Alternating steps from an even point: chord then each of the two rims.
    return all(len(list(cycles([(v+j)%m for v in p])))==1 for j in [0,1])

def literal(p,S):
    n=2*len(p)
    signs=[0]*n
    succ=[(i+1)%n for i in range(n)]
    for i in S:
        a,b=2*i,2*p[i]+1
        signs[a],signs[b]=1,-1
        succ[a],succ[b]=succ[b],succ[a]
    profile=tuple(sorted(sum(signs[i] for i in C) for C in cycles(succ)))
    # Peel the remaining vertices in rim order, starting just after a deleted one.
    start=2*S[0]
    pending=False
    for j in range(1,n+1):
        if signs[(start+j)%n]:
            if pending: return False,profile
        else:pending=not pending
    return True,profile

def runs(m,S):
    sel=set(S)
    first=next(i for i in range(m) if i not in sel)
    sizes=[]
    length=0
    for j in range(1,m+1):
        if (first+j)%m in sel:length+=1
        elif length:
            sizes.append(length)
            length=0
    inside=[-(r+1)//2 for r in sizes if r%2]
    return max(sizes)==1,tuple(sorted(inside+[-sum(inside)]))

def small():
    for m in (3,5,7):
        stats=Counter()
        total=0
        for p in permutations(range(m)):
            if not p1f(p):continue
            total+=1
            for k in range(1,m+1,2):
                tab=Counter(literal(p,S) for S in combinations(range(m),k))
                if tab[True,(-k,k)]:
                    cat='two'
                elif any(ok and count for (ok,_),count in tab.items()):
                    cat='failure'
                else:
                    cat='no'
                stats[k,cat]+=1
                if m==7 and k==3 and p==(1,2,3,4,5,6,0):
                    print('smallest example',dict(tab))
        print('all permutations',m,total,dict(stats))
        if m<7:assert not any(cat=='failure' for k,cat in stats)

def family():
    for m in range(3,18,2):
        p=tuple((i+1)%m for i in range(m))
        assert p1f(p)
        cnt=0
        for k in range(1,m):
            answers=0
            two=[]
            for S in combinations(range(m),k):
                ok,vals=literal(p,S)
                assert (ok,vals)==runs(m,S)
                cnt+=1
                answers+=ok
                if ok:assert vals==(-1,)*k+(k,)
                if len(vals)==2:two.append(vals[-1])
            if k%2:assert max(two)==(k+1)//2
            if 2*k+1==m:assert answers==m
            if 2*k>m:assert not answers
        print('shift',m,cnt)
    for k in (31,501,5001):
        m=2*k+1
        p=tuple((i+1)%m for i in range(m))
        assert p1f(p)
        assert literal(p,tuple(range(0,2*k,2)))==(True,(-1,)*k+(k,))
        assert literal(p,tuple(range(k)))==(False,(-(k+1)//2,(k+1)//2))
        print('large examples',m,k,k+1,(k+1)//2)

if __name__=='__main__':
    small()
    family()

