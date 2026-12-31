"""Check the explicit signed-index routes in ultra_review_21.md against raw edges.
Indices are encoded as 2*i for +i and 2*i+1 for -i, including -0.
"""
from ultra_check_21_verify import build
import sys


def P(i): return i*2
def T(i): return i*2+1


def check(n):
    g = build(n)
    M = n+1
    L,p,q,r = range(n-4,n)
    K = list(range(4,L+1,2))
    H = [0]+K+[p,q]
    J = [1,2]+[k-1 for k in K]
    R = [P(0), T(1), P(p), P(q)]
    for k in reversed(K):
        R.extend([T(k-1),P(k)])
    R.append(T(2))
    S = [v^1 for v in reversed(R)]
    assert sorted(v//2 for v in R) == list(range(n-1))
    assert sum(g[u^1][v][0]-M for u,v in zip(R,R[1:]+R[:1])) == 1

    def arc(C,x,y):
        a = C.index(x)
        b = C.index(y)
        return (C+C)[a:b+1+(len(C) if b<a else 0)]

    def check_route(z,x,y,cost):
        assert z[0] == x and z[-1] == y
        assert len(set(v//2 for v in z)) == len(z)
        vertices = [t for v in z for t in (v,v^1)]
        assert len(set(vertices)) == len(vertices)
        w = sum(g[u][v][0] for u,v in zip(vertices,vertices[1:]))
        assert w < cost, (n,x,y,z,w,cost)

    def route(i,j):
        x,y = P(i),P(j)
        if i in H and j in H: return arc(R,x,y)
        if i in J and j in J: return arc(S,x,y)
        if i == r:
            if j in H: return [x]+arc(R,P(0),y)
            return [x,T(L)]+arc(S,P(L-1),y)
        if j == r and i in H: return arc(R,x,T(1))+[y]
        if i in J:
            if i == 1:
                if j == 0: return [x,T(2),y]
                return [x,T(0)]+list(map(P,range(2,j+1)))
            if i == 2:
                if j == r: return [x,T(1),y]
                if j == 0: return [x,T(1),P(r),y]
                return [x,T(1)]+arc(R,P(p),y)
            if j == r: return [x]+arc(R,P(i+1),T(1))+[y]
            return [x]+arc(R,P(i+1),y)
        assert i in H and j in J
        if i == 0: return [x,P(1)]+arc(S,P(2),y)
        if i in K and i<L:
            if j != i-1: return [x]+arc(S,P(i+1),y)
            if i == 4: return [x]+arc(S,P(5),P(2))+[y]
            return [x,T(i-3),P(i-2),y]
        if j == L-1:
            if i == L: return [x,T(L-3),P(L-2),y]
            return list(map(P,range(i,r+1)))+[T(L),y]
        return arc(R,x,P(L))+[T(r)]+arc(S,P(1),y)

    for i in range(n):
        for d in range(2,n):
            j = (i+d)%n
            if i == 0 and j == 2: continue
            check_route(route(i,j),P(i),P(j),-M+d)

    special = {
        1: ([P(1),T(2)], [T(1),T(0),P(2)]),
        2: ([P(2),T(4),T(3)], [T(2),T(1),P(p),P(q)]+list(map(T,range(L-1,3,-1)))+[P(3)]),
        L: ([P(L),T(r),T(q),T(p)], list(map(T,range(L,0,-1)))+[P(p)]),
        q: ([P(q),T(L-1),P(L),T(r)], list(map(T,range(q,0,-1)))+[P(r)]),
        r: ([P(r),T(L),P(L-1),T(q),T(p),P(1),T(0)], [T(r),P(1),T(2),P(0)])
    }
    for i in list(range(n))+[None]:
        d = 1 if i is not None else 2
        if i is None: i = 0
        j = (i+d)%n
        if i == p:
            assert sum(g[u^1][v][0]-M for u,v in zip(R,R[1:]+R[:1]))-1==0
            continue
        for t in (0,1):
            x,y = P(i)+t,T(j)-t
            if i in special: z = special[i][t]
            else: z = arc(R if x in R else S,x,y)
            check_route(z,x,y,d)
    assert g[1][0][0]+g[0][4][0] < M+2
    print('n',n,'all explicit routes checked',n*(n-2)-1,'long endpoint pairs')


if __name__ == '__main__':
    for n in map(int,sys.argv[1:] or [10,12,14,16,18,20,32,64,100]):
        check(n)
