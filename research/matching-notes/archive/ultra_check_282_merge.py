"""Independent verification for review 282, Python 3.11, no third-party packages."""
from itertools import combinations
from random import Random
from collections import Counter


def pairings(U):
    if not U:
        yield ()
        return
    x=U[0]
    for y in U[1:]:
        for R in pairings([i for i in U[1:] if i!=y]):
            yield ((x,y),)+R


def path_edges(paths):
    return [(i,j) for A in paths for i,j in zip(A,A[1:])]


def covers(paths,V):
    # Returns None if the path graph cannot pair V.
    pairs=[]
    for seq in paths:
        start=None
        for i in seq:
            if i not in V:
                if start is not None:
                    return None
            elif start is None:
                start=i
            else:
                pairs.append((start,i))
                start=None
        if start is not None:
            return None
    return pairs


def minimal_pins(M,P):
    n=len(M)
    diff=[]
    for r in range(1,1<<n):
        A={v for j,e in enumerate(M) if r>>j&1 for v in e}
        if covers(P,A) is not None:
            diff.append(r)
    for s in range(n+1):
        for C in combinations(range(n),s):
            if all(any(r>>i&1 for i in C) for r in diff):
                return C
    raise AssertionError


def audit(M,P,pins):
    M=list(M)
    E=path_edges(P)
    c=len(P)
    s=len(pins)
    B=4*s+2*c
    universe={a for e in M for a in e}
    assert sorted(universe)==sorted(x for r in P for x in r)
    top_violations=0

    def boundary(A):
        return 2*len(A)-2*sum(i in A and j in A for i,j in E)

    def comps(A,omit=-1):
        todo=set(A)
        edges=E+[e for j,e in enumerate(M) if j!=omit]
        while todo:
            piece={todo.pop()}
            while True:
                old=len(piece)
                for u,v in edges:
                    if u in piece and v in todo:
                        todo.remove(v)
                        piece.add(v)
                    if v in piece and u in todo:
                        todo.remove(u)
                        piece.add(u)
                if len(piece)==old:
                    break
            yield piece

    def merge(A,U):
        assert not A&U and boundary(A|U)<=B+4
        return A|U

    def children(D):
        R=set()
        for C in comps(D):
            assert 2<=boundary(C)<=B
            # Look for a bridge, explicitly retaining parallel segment copies.
            for j,(x,y) in enumerate(M):
                if x in C:
                    parts=list(comps(C,j))
                    if len(parts)==2:
                        break
            else:
                raise AssertionError
            S,T=parts
            assert boundary(S)+boundary(T)==boundary(C)
            L=[Y-{x,y} for Y in (S,T)]
            assert all(boundary(Y)<=boundary(C) for Y in L)
            U=merge(children(L[0]),children(L[1]))
            R=merge(R,merge(U,{x,y}))
        assert D==R
        return R

    W=universe-{x for j in pins for x in M[j]}
    assert boundary(W)<=B
    Z=children(W)
    for r,j in enumerate(pins,1):
        Z=merge(Z,set(M[j]))
        assert boundary(Z)<=2*c+4*(s-r)
        if r<s and boundary(Z)>4*s:
            top_violations+=1
    assert Z==universe
    return top_violations


def all_small():
    by_size=Counter()
    count=0
    for n in range(2,9,2):
        for M in pairings(list(range(n))):
            for mask in range(1<<(n-1)):
                P=[[0]]
                for j in range(1,n):
                    if mask>>(j-1)&1:
                        P.append([])
                    P[-1].append(j)
                pins=minimal_pins(M,P)
                count+=audit(M,P,pins)
                by_size[n,len(pins)]+=1
    print('all small',sum(by_size.values()),sorted(by_size.items()),'nonfinal 4s violations',count)


def counter(s):
    # s >= 2 is any proposed bound; actual forced set here has size two.
    P=[[0,1],[2,3]]+[[i] for i in range(4,2*s+6)]
    M=[(i,i+1) for i in range(0,2*s+6,2)]
    if s<=6:
        assert minimal_pins(M,P)==(0,1)
    assert audit(M,P,(0,1))==1
    assert len(P)==2*s+4
    assert 2*(len(P)-1)>4*s


def graph_trial(rng,n,q):
    P=[[0]]
    for j in range(1,n):
        if rng.randrange(5)==0:
            P.append([])
        P[-1].append(j)
    H=path_edges(P)
    edges=H+[(i,j) for i,j in combinations(range(n),2) for _ in range(rng.choice([0,0,0,1,2]))]
    w=[rng.randrange(-10**45,10**45) for _ in edges]
    pw={e:w[i] for i,e in enumerate(H)}

    def pm(U):
        if not U:
            yield []
            return
        v=min(U)
        for i,(x,y) in enumerate(edges):
            if x==v and y in U:
                for a in pm(U-{v,y}):
                    yield [i]+a

    best={}
    for a in pm(set(range(n))):
        r=sum(w[i] for i in a)%q
        b=[i for i in a if i>=len(H)]
        if r not in best or len(b)<len(best[r]):
            best[r]=b
    mx=0
    for r,b in best.items():
        M=[edges[i] for i in b]
        V={x for e in M for x in e}
        Q=[[x for x in a if x in V] for a in P]
        Q=[a for a in Q if a]
        pins=minimal_pins(M,Q)
        mx=max(mx,len(pins))
        audit(M,Q,pins)
        unused=set(range(n))-V
        C=sum(pw[e] for e in covers(P,unused))
        assert (C+sum(w[j] for j in b))%q==r
        def path_cost(i,j):
            return (sum(pw[x,x+1] for x in range(i,j,2))
                    -sum(pw[x,x+1] for x in range(i+1,j,2)))
        for mask in range(1,1<<len(b)):
            selected={v for i,e in enumerate(M) if mask>>i&1 for v in e}
            segs=covers(Q,selected)
            if segs is not None:
                common=sum(w[b[i]] for i in range(len(b)) if not mask>>i&1)
                uncompressed=common+sum(pw[e] for e in covers(P,unused|selected))
                compressed=common+sum(path_cost(*e) for e in segs)
                assert uncompressed==compressed+C and uncompressed%q!=r
    # Verify the interval DP using the observed bound for these witnesses.
    L=2*mx+2*len(P)+2
    full=(1<<n)-1
    dp={0:{0}}
    for j,(x,y) in enumerate(edges):
        dp.setdefault((1<<x)|(1<<y),set()).add(w[j]%q)
    for size in range(4,n+1,2):
        for i in range(2,size//2+1,2):
            left=[x for x in dp if x.bit_count()==i]
            right=[x for x in dp if x.bit_count()==size-i]
            for a in left:
                for b in right:
                    c=a|b
                    if a&b or (c&~(c<<1)).bit_count()>L:
                        continue
                    dp.setdefault(c,set()).update((u+v)%q for u in dp[a] for v in dp[b])
    assert dp.get(full,set())==set(best)
    return len(best)


if __name__=="__main__":
    all_small()
    for s in range(2,20):
        counter(s)
    rng=Random(282)
    vals=[graph_trial(rng,n,q) for n in (2,4,6,8,10,12)
          for q in (1,2,3,4,5,6,8,11) for _ in range(8)]
    print('weighted cases',len(vals),'reachable residues',sum(vals))

