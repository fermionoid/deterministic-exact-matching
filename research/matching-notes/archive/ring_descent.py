"""Fixed-cardinality two-hole states on a red/blue alternating Hamilton ring.
Neither the reverse tree nor projected BFS is claimed to have polynomial size.
Vertices 0--1 (blue), 1--2 (red), and so on. Extra red chords have equal sides.
"""
from collections import deque
from operator import index


def side(u):
    return ((u//2)^u)&1


def B(u):
    return u^1


def e(u,v):
    return (u,v) if u<v else (v,u)


class Ring:
    def __init__(self,D,r,chords):
        D,r=index(D),index(r)
        if not 2<=r<=D or D%2 or r%2:
            raise ValueError("D,r must be even, 2 <= r <= D")
        self.D=D
        self.r=r
        self.n=2*D
        self.inc=[[] for _ in range(self.n)]
        chords={e(index(i),index(j)) for i,j in chords}
        for i,j in sorted(chords):
            if not (0<=i<j<self.n and side(i)==side(j) and self.H(i)!=j):
                raise ValueError("invalid chord")
            self.inc[i].append(j)
            self.inc[j].append(i)
        self.chords=frozenset(chords)
        self.red=self.chords|frozenset(e(i,self.H(i)) for i in range(1,self.n,2))
        self.blue=frozenset((i,i+1) for i in range(0,self.n,2))
        self.E=self.red|self.blue

    def H(self,u):
        return (u+(1 if u&1 else -1))%self.n

    def h(self,u):
        return e(u,self.H(u))

    def state(self,M):
        if (len(M)!=self.D-1 or len(self.red&M)!=self.r-2 or not M<=self.E
            or len({u for t in M for u in t})!=self.n-2):
            raise ValueError("invalid state")
        return tuple(i for i in range(self.n) if not any(i in p for p in M))

    def success(self,X):
        M,u,v=X
        for a in self.inc[u]+[self.H(u)]:
            w=B(a)
            if e(a,w) in M and e(v,w) in self.red:
                return M-{e(a,w)}|{e(u,a),e(v,w)}

    def anchor(self,i=0):
        D=self.D
        i=index(i)%D
        u=2*i
        v=2*((i+self.r-2)%D)+1
        M=frozenset(self.h(2*((i+j)%D)+1) if j<self.r-2 else
                    (2*((i+j)%D),2*((i+j)%D)+1)
                    for j in range(D) if j!=self.r-2)
        return M,u,v

    def forward(self,X):
        M,u,v=X
        a=self.H(u)
        for w in self.inc[a]:
            if e(a,w) in M:
                return M-{e(a,w)}|{e(u,a)},w,v
        if v==B(u):
            return M-{e(a,B(a))}|{e(u,v)},B(a),a
        t=B(v)
        w=next(z for z in [self.H(t)]+self.inc[t] if e(t,z) in M)
        return M-{e(a,B(a)),e(t,w)}|{e(u,a),e(v,t)},B(a),w

    def descent(self,X,i=0):
        target=self.anchor(i)[0]
        M,u,v=X
        if {u,v}!=set(self.state(M)):
            raise ValueError("wrong holes")
        yield X
        for _ in range(self.D*(1+len(M&self.chords))-1):
            if X[0]==target:
                return
            X=self.forward(X)
            yield X
        if X[0]!=target:
            raise ArithmeticError("descent bound exceeded")

    def predecessors(self,X):
        M,p,q=X
        # Undo a front removal.
        for w in self.inc[p]:
            u=self.H(w)
            if e(w,u) in M:
                yield M-{e(w,u)}|{e(w,p)},u,q
        # Undo a slide of a single free blue pair.
        if q==B(p):
            u=self.H(q)
            if e(u,B(u)) in M:
                yield M-{e(u,B(u))}|{e(q,p)},u,B(u)
        # Undo a shift with or without a rear removal.
        a=B(p)
        u=self.H(a)
        if e(u,a) not in M:
            return
        for t in [self.H(q)]+self.inc[q]:
            v=B(t)
            if e(v,t) in M:
                yield M-{e(u,a),e(v,t)}|{e(a,p),e(t,q)},u,v

    def reverse_tree(self):
        """Fixed ordering of holes; all root orientations are used. No visited set."""
        for i in range(self.D):
            M,u,v=self.anchor(i)
            for a,b in ((u,v),(v,u)):
                stack=[(M,a,b)]
                while stack:
                    X=stack.pop()
                    yield X
                    for Y in self.predecessors(X):
                        if not Y[0]<=self.blue|(self.red-self.chords):
                            stack.append(Y)

    def search(self,merge=False):
        """Full reverse search, or experimental one-state-per-holes heuristic."""
        seen=set()
        queue=deque()
        for i in range(self.D):
            M,u,v=self.anchor(i)
            queue.extend(((M,u,v),(M,v,u)))
        used=0
        while queue:
            X=queue.popleft()
            M,u,v=X
            Q=self.success(X)
            if Q:
                return Q,used
            key=(u,v) if merge else X
            if key in seen:
                continue
            seen.add(key)
            used+=1
            queue.extend(self.predecessors(X))
        return None,used
