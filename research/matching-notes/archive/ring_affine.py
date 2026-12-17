"""Test affine representative search on both directions of the two-hole ring.
No proof of completeness of search. zero() detects existence of a closed
set of failing witnesses spanning the local neighbor data on each hole pair.
"""
from collections import defaultdict,deque
from ring_descent import Ring,e
from ring_closure import next_states,random_short
from random import Random


def pivot(v,basis,update=True):
    while v:
        i=v.bit_length()-1
        if i not in basis:
            if update:basis[i]=v
            return True
        v^=basis[i]
    return False


class Model:
    def __init__(self,G,edges=False,wide=True,kgroup=False,ordered=False,pure=False):
        self.G=G
        self.edges=edges
        self.wide=wide
        self.kgroup=kgroup
        self.ordered=ordered
        self.pure=pure
        self.enc={f:2<<i for i,f in enumerate(sorted(G.E if edges else G.chords))}
    def key(self,X):
        M,p,q=X
        K=(p,q) if self.ordered else e(p,q)
        return (K,len(M&self.G.chords)) if self.kgroup else K
    def vec(self,X):
        return 1+sum(self.enc.get(t,0) for t in X[0])
    def roots(self):
        for i in range(self.G.D):
            X=self.G.anchor(i)
            yield X
            if self.ordered:
                yield X[0],X[2],X[1]
    def expand(self,X):
        M,p,q=X
        for u,v in (((p,q),) if self.ordered else ((p,q),(q,p))):
            if self.pure:
                yield from self.G.predecessors((M,u,v))
            else:
                yield from next_states(self.G,M,u,v,self.wide)
    def search(self,shuffle=0):
        G=self.G
        basis=defaultdict(dict)
        queue=deque(self.roots())
        used=0
        rand=Random(shuffle)
        while queue:
            X=queue.popleft()
            if G.success(X):
                return G.success(X),used
            if not pivot(self.vec(X),basis[self.key(X)]):
                continue
            used+=1
            if shuffle:
                nbs=list(self.expand(X))
                rand.shuffle(nbs)
                queue.extend(nbs)
            else:queue.extend(self.expand(X))
        return None,used
    def zero(self):
        G=self.G
        A=[]
        hit=0
        for X in G.reverse_tree():
            if not self.ordered and X[1]>X[2]:
                continue
            if G.success(X):
                hit+=1
                continue
            A.append((self.key(X),self.vec(X),[(self.key(Y),self.vec(Y)) for Y in self.expand(X)]))
        if not hit:return None
        total=len(A)
        loops=0
        while A:
            L=defaultdict(dict)
            for k,x,_ in A:
                pivot(x,L[k])
            def bad(k,x):
                return pivot(x,L[k],False)
            if any(bad(self.key(z),self.vec(z)) for z in self.roots()):return False
            loops+=1
            C=[a for a in A if not any(bad(k,x) for k,x in a[2])]
            if len(C)==len(A):
                return total,hit,len(C),loops
            A=C
        return False


if __name__=="__main__":
    rng=Random(143)
    for D in (12,16,20,24,28,32,36,40,44,48):
        t=0
        for _ in range(160):
            C=random_short(D,rng,rng.randint(max(1,D//8),D//4))
            G=Ring(D,D//2,C)
            model=Model(G,edges=True)
            if model.search()[0]:continue
            t+=1
            if G.search()[0]:
                print('failure',D,C,model.zero(),flush=True)
                break
        print('sampled',D,t,flush=True)
