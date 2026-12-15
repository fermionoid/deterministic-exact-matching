"""Independent checks of compression, forcing, bridge recursion and lifting.
Construct trees for enumerated lexicographic optima; no calls to paper.solve."""
from collections import Counter
from itertools import combinations
from random import Random


def pm(V,edges):
    at={x:[] for x in V}
    for j,(u,v) in enumerate(edges):
        at[u].append((j,v))
        at[v].append((j,u))
    def rec(live):
        if not live:
            yield frozenset()
            return
        x=min(live)
        for e,y in at[x]:
            if y in live:
                for M in rec(live-{x,y}):
                    yield M|{e}
    return list(rec(set(V)))


def run(n,E,S,X,ct,large=False):
    paths=[[]]
    for v in range(n):
        if v and S[v-1] is None:paths.append([])
        paths[-1].append(v)
    sids=set(S)-{None}
    chords=sorted(X-sids)
    pair=[E[e][:2] for e in chords]
    T={v for x in pair for v in x}
    H=pair[:]
    def segment(i,j):
        assert (j-i)%2==0 and i<=j
        return set(S[i:j:2]) if i<j else set()
    def p(M):return sum(E[e][3] for e in M)%2
    def cost(M):return sum(E[e][2] for e in M)
    tag=[E[e][3] for e in chords]
    K=set();sequences=[];add={};empty=[];flips=[]
    for path in paths:
        R=sorted(set(path)&T)
        if not R:
            F=segment(path[0],path[-1]+1)
            K|=F
            empty.append(sorted(F,key=lambda j:min(E[j][:2])))
            continue
        sequences.append(R)
        prefix=segment(path[0],R[0])
        K|=prefix
        for i,a in enumerate(R):
            b=R[i+1] if i+1<len(R) else path[-1]+1
            inside=segment(a+1,b)
            K|=inside
            add[a]=(sorted(prefix,reverse=True) if i==0 else [])+sorted(inside)
            if i+1<len(R):
                delta=segment(a,b+1)^inside
                H.append((a,b));tag.append(p(delta));flips.append(delta)
    assert K|set(chords)==X
    M=set(range(len(chords)))
    neg={j for j,e in enumerate(chords) if E[e][2]<0}
    if large:
        pins={0}
        # The deep family has no negative edge and is independently known
        # to be forced by chord 0. The recursion must still find all bridges.
        assert not neg
    else:
        choices=pm(T,H)
        def parity(Y):return sum(tag[j] for j in Y)%2
        for Y in choices:
            W=set(K)
            for j in Y:
                if j in M:W.add(chords[j])
                else:W^=flips[j-len(chords)]
            assert sorted(v for e in W for v in E[e][:2])==list(range(n))
            assert p(W)==p(K)^parity(Y)
            assert cost(W)==sum(E[chords[j]][2] for j in Y&M)
            if neg<=Y and parity(Y)==parity(M):assert Y==M
        ct['lifts']+=len(choices)
        pins=next(neg|set(q) for k in [0,1,2] for q in combinations(sorted(M-neg),k)
                  if all(not (neg|set(q))<=Y or Y==M for Y in choices))
    s=len(neg)+2;B=4*s+2*len(paths);L=B//2+2
    def d(U):
        return (sum((a in U)!=(b in U) for a,b in H[len(chords):])
                +sum(int(R[0] in U)+int(R[-1] in U) for R in sequences))
    def width(U):
        return sum(x-1 not in U for x in U)
    def node(U):
        ct['nodes']+=1
        ct['max_runs']=max(ct['max_runs'],width(U))
        assert width(U)<=L
        return U
    def together(A,B):
        assert not A&B
        return node(A|B)
    def single(e):return node(set(E[e][:2]))
    def leaf(j):
        W=single(chords[j])
        for a in H[j]:
            for e in add[a]:
                W=together(W,single(e))
                assert width(W)<=2
        return W
    def comps(U,skip=None):
        adj={v:set() for v in U}
        for j,(a,b) in enumerate(H):
            if j!=skip and a in U and b in U:
                adj[a].add(b);adj[b].add(a)
        out=[]
        while U:
            t=min(U);S={t};q=[t]
            while q:
                x=q.pop()
                for y in adj[x]-S:
                    S.add(y);q.append(y)
            U=U-S;out.append(S)
        return out
    def gather(U,depth):
        assert d(U)<=B
        parts=comps(U)
        assert sum(map(d,parts))==d(U)
        W=set();Z=set()
        for P in parts:
            W=together(W,bridge(P,depth));Z|=P
            assert d(Z)<=B
        return W
    def bridge(U,depth):
        ct['bridges']+=1
        ct['max_depth']=max(ct['max_depth'],depth)
        for j,(a,b) in enumerate(pair):
            if a in U and b in U:
                parts=comps(U,j)
                if len(parts)==2:break
        else:raise AssertionError(('no matching bridge',U,H))
        A,D=parts
        if a not in A:A,D=D,A
        assert b in D and d(A)+d(D)==d(U)
        assert d(A-{a})<=d(U) and d(D-{b})<=d(U)
        assert d(U-{a,b})<=B+4
        W=together(gather(A-{a},depth+1),gather(D-{b},depth+1))
        return together(W,leaf(j))
    leftovers=T-{x for j in pins for x in H[j]}
    assert d(leftovers)<=B
    W=gather(leftovers,1)
    for j in pins:
        W=together(W,leaf(j))
        leftovers.update(H[j])
        assert d(leftovers)<=B
    for F in empty:
        R=set()
        for e in F:R=together(R,single(e))
        W=together(W,R)
    assert W==set(range(n))
    ct['optima']+=1
    ct['negative']+=int(bool(neg))
    ct['two_more_pins']+=int(len(pins-neg)==2)
    ct['parallel_segment']+=int(len(H)>len({tuple(sorted(e)) for e in H}))


def sample():
    R=Random(271803)
    C=Counter()
    for i in range(1500):
        n=2*R.randint(1,7)
        S=[];E=[]
        for j in range(n-1):
            if i%3 and R.random()<.25:
                S.append(None);continue
            S.append(len(E));E.append((j,j+1,0,R.randrange(2)))
        for j in range(R.randrange(2*n+1)):
            a,b=R.sample(range(n),2)
            E.append((a,b,R.choice([0,0,3] if i%2 else [-3,-1,0,0,5]),R.randrange(2)))
        rows=pm(range(n),[e[:2] for e in E])
        for p in [0,1]:
            A=[x for x in rows if sum(E[e][3] for e in x)%2==p]
            if not A:continue
            def key(M):
                return sum(E[e][2] for e in M),len(M-set(S))
            q=min(map(key,A))
            for X in A:
                if key(X)==q:run(n,E,S,X,C)
    print('sample',dict(C))


def deep(m):
    # First m pairs A_i,B_i in order. Chord i connects B_i to A_{i-1}.
    # Every alternating cycle includes chord 0. Add 0/2/4 free interior
    # vertices in each gap plus a free prefix and suffix.
    pos=[2]
    for j in range(1,2*m):pos.append(pos[-1]+1+2*(j%3))
    n=pos[-1]+5
    E=[(i,i+1,0,0) for i in range(n-1)]
    S=list(range(n-1))
    for i in range(m):
        E.append((pos[2*i+1],pos[2*((i-1)%m)],0,int(i==0)))
    X=set(range(n-1,len(E)))|{0}
    for a,b in zip(pos,pos[1:]+[n]):
        X.update(range(a+1,b,2))
    C=Counter()
    run(n,E,S,X,C,large=True)
    print('deep',n,m,dict(C))


def two_required():
    for t in [0,2]:
        n=10+t
        E=[(i,i+1,0,0) for i in range(n-1)]
        S=list(range(n-1))
        if t:E.append((0,1,-1,0))
        E.extend((a+t,b+t,0,p) for a,b,p in [
            (0,4,0),(1,6,1),(2,7,0),(3,8,1),(5,9,1)])
        X=set(range(n-1,len(E)))
        feasible=[m for m in pm(range(n),[e[:2] for e in E]) if sum(E[i][3] for i in m)%2]
        def cost(Q):return sum(E[j][2] for j in Q)
        assert [m for m in feasible if cost(m)<=cost(X)]==[X]
        C=Counter()
        run(n,E,S,X,C)
        assert C['two_more_pins']==1
        print('two extra pins',n,dict(C))


if __name__=='__main__':
    sample()
    two_required()
    deep(80)
