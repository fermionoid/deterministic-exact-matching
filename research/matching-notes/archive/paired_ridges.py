"""Two spanning trees from the same ridges of two odd cycles. Standard library only.

Use solve(pi) for every d, or instance = Pencil(pi) and instance.trees(d).
A ridge is (R, left_pair, right_pair); label order on the left is range(n).
A missing diagonal in one specialization is never interpreted as NO.
"""
from collections import deque
from math import gcd
from operator import index


def rank(rows):
    """Rational rank by eliminating with primitive integer rows."""
    piv = {}
    for row in rows:
        a = list(row)
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in piv:
                piv[i] = a
                break
            b = piv[i]
            den = gcd(a[i], b[i])
            p, q = b[i] // den, a[i] // den
            common = 0
            for j in range(i, len(a)):
                a[j] = p*a[j]-q*b[j]
                common = gcd(common, a[j])
            if common > 1:
                for j in range(i+1, len(a)):
                    a[j] //= common
    return len(piv)


def shared_degree(P, Q):
    """The nullity of the Sylvester matrix (P not zero)."""
    P, Q = list(map(index,P)), list(map(index,Q))
    while P and not P[-1]:
        P.pop()
    if not P:
        raise ValueError("first polynomial must be nonzero")
    a = len(P)-1
    b = len(Q)-1
    while b >= 0 and not Q[b]:
        b -= 1
    if b < 0:
        return a
    rows = [[0]*i+P+[0]*(b-1-i) for i in range(b)]
    rows.extend([0]*i+Q[:b+1]+[0]*(a-1-i) for i in range(a))
    return a+b-rank(rows)


def simple(P):
    """Require the declared degree as well as squarefreeness."""
    return bool(P[-1]) and not shared_degree(P, [j*a for j,a in enumerate(P) if j])


def pair(u, v):
    return (u, v) if u < v else (v, u)


def cycle(L):
    return tuple(zip(L, L[1:]+L[:1]))


def partners(L, p):
    j = L.index(p)
    T = L[j+1:]+L[:j]
    return {u: v for a,b in zip(T[::2], T[1::2]) for u,v in ((a,b),(b,a))}


def starting_weights(U, V, p=0):
    """At zero extra edge weight, give the factors disjoint root moduli."""
    A, B = partners(U, p), partners(V, p)
    left, right = ({pair(u,v): 1 for u,v in W.items()} for W in (A,B))
    seen = {p}
    j = 0
    for v in U:
        if v in seen:
            continue
        h = 0
        q = v
        while q not in seen:
            seen.update((q,A[q]))
            h += 1
            q = B[A[q]]
        j += 1
        left[pair(v,A[v])] = 1 << (j*h)
    return left, right


def matrix(L, weights, other):
    A = [[0]*len(L) for _ in L]
    for i,j in cycle(L):
        w = weights.get(pair(i,j), other)
        A[i][j], A[j][i] = w, -w
    return A


def kernel(L, A):
    """Positive vector of opposite minors, in the common label order."""
    ans = [1]*len(L)
    for j,u in enumerate(L):
        M = L[j+1:]+L[:j]
        for a,b in zip(M[::2], M[1::2]):
            ans[u] *= A[a][b]
    return ans


def compute(A, B, x, d):
    """Return P through z^d and G_1,...,G_d. Valid also for zero x entries."""
    Z = range(len(x))
    W = [[0]*len(x) for i in Z]
    for i in Z:
        for h in Z:
            w = A[i][h]*x[h]
            if w:
                for j in Z:
                    W[i][j] += w*B[h][j]
    # W = AXB, L = WX. Euler's formula gives 2j c_j = trace(G_j X).
    links = [[(h, W[i][h]*x[h]) for h in Z if W[i][h]*x[h]] for i in Z]
    P, matrices = [1], []
    for ell in range(1,d+1):
        G = [[-P[-1]*w for w in row] for row in W]
        if matrices:
            last = matrices[-1]
            for i in Z:
                for h, val in links[i]:
                    for j in Z:
                        G[i][j] += val*last[h][j]
        numer = sum(G[i][i]*x[i] for i in Z)
        assert numer % (2*ell) == 0
        P.append(numer//(2*ell))
        matrices.append(G)
    return P, matrices


def components(n, edges):
    adj = [[] for _ in range(n)]
    for u,v in edges:
        adj[u].append(v)
        adj[v].append(u)
    roots = [-1]*n
    pieces = []
    for i in range(n):
        if roots[i] != -1:
            continue
        Q = [i]
        roots[i] = len(pieces)
        for u in Q:
            for v in adj[u]:
                if roots[v] == -1:
                    roots[v] = roots[i]
                    Q.append(v)
        pieces.append(tuple(Q))
    return roots, pieces


def extend(n, rows, chosen):
    """Matroid intersection on the exposed rows. Either spanning or two partitions."""
    while len(chosen) < n-1:
        # Exchange graph from additions on side 1 to additions on side 2.
        extra = [j for j in range(len(rows)) if j not in chosen]
        starts, ends = set(), set()
        adj = [[] for _ in rows]
        for h, target in ((1,starts),(2,ends)):
            for removed in [None]+sorted(chosen):
                roots,_ = components(n, (rows[i][h] for i in chosen if i != removed))
                for j in extra:
                    a,b = rows[j][h]
                    if roots[a] == roots[b]:
                        continue
                    if removed is None:
                        target.add(j)
                    elif h == 1:
                        adj[removed].append(j)
                    else:
                        adj[j].append(removed)
        Q = deque(sorted(starts))
        pred = dict.fromkeys(starts)
        while Q:
            j = Q.popleft()
            if j in ends:
                while j is not None:
                    chosen.symmetric_difference_update({j})
                    j = pred[j]
                break
            for i in adj[j]:
                if i not in pred:
                    pred[i] = j
                    Q.append(i)
        else:
            left = components(n, (rows[i][1] for i in chosen if i not in pred))[1]
            right = components(n, (rows[i][2] for i in chosen if i in pred))[1]
            return left, right
    return None


def completion(L, R):
    """Neighbors of the unique odd run of R, or None."""
    kept = [j for j,u in enumerate(L) if u not in R]
    if len(kept) < 2:
        return None
    ans = []
    for a,b in zip(kept,kept[1:]+[kept[0]+len(L)]):
        if (b-a)%2 == 0:
            ans.append(pair(L[a], L[b%len(L)]))
    return ans[0] if len(ans)==1 else None


class Pencil:
    def __init__(self, pi, pivot=0):
        self.V = tuple(map(index, pi))
        self.n = n = len(self.V)
        self.U = tuple(range(n))
        self.m = m = n//2
        pivot = index(pivot)
        if n < 3 or n%2 == 0 or sorted(self.V)!=list(self.U) or not 0 <= pivot < n:
            raise ValueError("expected an odd permutation of order at least 3 and a valid pivot")
        a,b = starting_weights(self.U, self.V, pivot)
        x = [1]*n
        for u in range(1,4*m*m+2):
            self.A = A = matrix(self.U, a, u)
            self.B = B = matrix(self.V, b, u)
            P,G = compute(A,B,x,m)
            if simple(P):
                break
        else:
            raise ArithmeticError("squarefree specialization failed")
        self.alpha = kernel(self.U, A)
        self.beta = kernel(self.V, B)
        self.shifts = 0

        def missing(P,G):
            return shared_degree(P,[0]+[H[pivot][pivot] for H in G])

        count = missing(P,G)
        while count:
            for j in range(n):
                if j == pivot:
                    continue
                for delta in range(1,4*m+5):
                    v = x[:]
                    v[j] += delta
                    P,G = compute(A,B,v,m)
                    if simple(P) and missing(P,G)<count:
                        x, count = v,missing(P,G)
                        self.shifts += 1
                        break
                else:
                    continue
                break
            else:
                raise ArithmeticError("root splitting failed")
        for delta in range(m*(n-1)+1):
            v = x[:]
            v[pivot] += delta
            P,G = compute(A,B,v,m)
            if all(rank(H)==n-1 for H in G):
                self.x, self.P, self.G = tuple(v), P, G
                self.delta = delta
                break
        else:
            raise ArithmeticError("full simultaneous rank not achieved")

    def _value(self,H,left,right):
        return sum(self.alpha[i]*H[i][j]*self.beta[j] for i in left for j in right)

    def extract(self,d,left,right):
        """Return a two-sided crossing certified nonzero at the current point."""
        d = index(d)
        if not 1 <= d <= self.m:
            raise ValueError("bad layer")
        left, right = tuple(left), tuple(right)
        if not self._value(self.G[d-1],left,right):
            return None
        v = list(self.x)
        S = set(self.U)
        while len(S) > 2*d-1:
            for i in sorted(S):
                old,v[i] = v[i],0
                H = compute(self.A,self.B,v,d)[1][-1]
                if self._value(H,left,right):
                    S.remove(i)
                    break
                v[i] = old
            else:
                raise ArithmeticError("could not preserve a nonzero value")
        a,b = completion(self.U,S), completion(self.V,S)
        assert a and b and len(set(a)&set(left))==len(set(b)&set(right))==1
        return tuple(sorted(S)),a,b

    def diagonal(self,d):
        """One common 2d-set if seen. None is inconclusive."""
        if not 1 <= d <= self.m:
            raise ValueError("bad layer")
        G = self.G[d-1]
        for i in self.U:
            if G[i][i]:
                ridge = self.extract(d,(i,),(i,))
                return tuple(sorted(ridge[0]+(i,)))
        return None

    def trees(self,d):
        """Return n-1 triples (R, left_pair, right_pair)."""
        d = index(d)
        if not 1 <= d <= self.m:
            raise ValueError("bad layer")
        G = self.G[d-1]
        rows, chosen, seen = [], set(), set()
        while True:
            cut = extend(self.n, rows, chosen)
            if cut is None:
                return tuple(rows[j] for j in sorted(chosen))
            lefts,rights = cut
            left,right = next((a,b) for a in lefts for b in rights if self._value(G,a,b))
            ridge = self.extract(d,left,right)
            assert ridge[1:] not in seen
            seen.add(ridge[1:])
            rows.append(ridge)


def solve(pi):
    instance = Pencil(pi)
    return [instance.trees(d) for d in range(1,instance.m+1)]
