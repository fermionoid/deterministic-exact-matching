"""Finite tests for reconfiguration with both orientations and all local swaps."""
from collections import defaultdict,deque
from ring_descent import B,e,Ring
from random import Random


def next_states(G,M,p,q,wide=True):
    X=M,p,q
    yield G.forward(X)
    yield from G.predecessors(X)
    if wide:
        # Arbitrary first red move, including chords.
        for a in G.inc[p]:
            if e(a,B(a)) not in M:
                w=G.H(a) # a chord incident to p cannot be used (p is free).
                if e(a,w) not in M: # general red graphs
                    w=next(w for w in G.inc[a] if e(a,w) in M)
                yield M-{e(a,w)}|{e(p,a)},w,q
            elif q!=B(p):
                t=B(q)
                w=next(w for w in [G.H(t)]+G.inc[t] if e(w,t) in M)
                yield M-{e(t,w),e(a,B(a))}|{e(p,a),e(q,t)},B(a),w
            else:
                yield M-{e(a,B(a))}|{e(p,q)},B(a),a


def closure(G,wide=True,depth=0,include_q=False):
    S=defaultdict(list)
    ok=set()
    def key(X):
        M,p,q=X
        k=e(p,q)
        return (k,len(M&G.chords)) if include_q else k
    def expand(X):
        M,u,v=X
        return {Y for a,b in ((u,v),(v,u)) for Y in next_states(G,M,a,b,wide)}
    states=list(G.reverse_tree())
    domain=set(states)
    root={key(G.anchor(i)) for i in range(G.D)}
    hits=0
    for X in states:
        M,p,q=X
        if p>q:
            continue
        N=expand(X)
        assert N<=domain
        K=key(X)
        if G.success(X):
            hits+=1
        else:
            if any(G.success(Y) for Y in N) and depth>=1:
                continue
            S[K].append({key(Y) for Y in N})
    if hits==0:return None
    keep=set(S)
    while root<=keep:
        left={k for k in keep if any(Z<=keep for Z in S[k])}
        if left==keep:
            return len(states),hits,len(keep),len({key(X) for X in states})
        keep=left
    return False


def random_short(D,rng,h):
    C=[]
    for z in range(2):
        L=list(range(1+2*z,2*D,4))
        rng.shuffle(L)
        for i,j in zip(L[:h*2:2],L[1:h*2:2]):
            C.append(e((i+rng.randrange(2))%(2*D),(j+rng.randrange(2))%(2*D)))
    return C


def search(D,samples=100,depth=0,include_q=False):
    rng=Random(1337)
    yes=0
    for j in range(samples):
        h=rng.randint(max(1,D//8),D//4)
        C=random_short(D,rng,h)
        G=Ring(D,D//2,C)
        if G.success(G.anchor(0)): continue
        z=closure(G,True,depth,include_q)
        if z is None:continue
        if z:
            print("counter",D,j,z,C,flush=True)
            return
        yes+=1
    print('sample',D,samples,yes,flush=True)


if __name__=="__main__":
    for D in (8,12,16,20,24,28):
        search(D,130)
