"""A C-type corner with two distinct x values. No matrix or flow libraries."""
from itertools import combinations,permutations,product
from collections import deque
from functools import reduce
from operator import mul

def paths(s,out,t):
    if s==t:
        yield (s,)
    else:
        for z in out[s]:
            for p in paths(z,out,t):
                yield (s,)+p

def reach(R,u):
    done={u}
    todo=[u]
    while todo:
        a=todo.pop()
        for b in R[a]:
            if b not in done:
                todo.append(b)
                done.add(b)
    return done

def det(M):
    n=len(M)
    return sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(n),2))
               *reduce(mul,(row[p[i]] for i,row in enumerate(M)),1)
               for p in permutations(range(n)))

def trial():
    # Four lanes, each layer keeps vertical arcs and permits one extra transfer.
    moves=[(0,1),(1,2),(2,3),(3,0)]
    E={(4*t+i,4*t+4+i) for i in range(4) for t in range(4)}
    E.update((4*t+i,4*t+4+j) for t,(i,j) in enumerate(moves))
    out=[[] for i in range(20)]
    for a,b in E:
        assert a<b
        out[a].append(b)
    P={(i,j):list(paths(i,out,16+(j+1)%4)) for i,j in product(range(4),repeat=2)}
    A=[[len(P[i,j]) for j in range(4)] for i in range(4)]
    assert A==[[1,1,1,2],[1,1,1,1],[0,1,1,1],[0,0,1,1]]
    print('A',A,'det',det(A))
    def links(I,J):
        for p in permutations(J):
            for Q in product(*(P[i,j] for i,j in zip(I,p))):
                if sum(map(len,Q))==len(set().union(*Q)):
                    yield Q
    for n in range(1,5):
        for I in combinations(range(4),n):
            for J in combinations(range(4),n):
                assert bool(list(links(I,J)))==bool(det([[A[i][j] for j in J] for i in I]))
            if n in (1,3,4):
                assert bool(list(links(I,I)))==(n!=3)
    U=(1,2)
    T=(0,3)
    # Test all T-flows including alternative routing choices.
    for Q in links(T,T):
        B={(2*j,2*j+1) for j in range(20)}|{(2*i+1,2*j) for i,j in E}
        used={(2*j,2*j+1) for p in Q for j in p}|{(2*i+1,2*j) for p in Q for i,j in zip(p,p[1:])}
        residual=(B-used)|{(b,a) for a,b in used}
        R=[set() for i in range(40)]
        for a,b in residual:
            R[a].add(b)
        starts=[2*i for i in U]
        ends=[2*(16+(j+1)%4)+1 for j in U]
        reach_sets=[reach(R,s) for s in starts]
        relation=[[int(t in A) for t in ends] for A in reach_sets]
        assert relation==[[0,1],[1,0]]
        def sep(L):
            G=[set() for i in range(40)]
            for a,b in residual-set(L):
                G[a].add(b)
            return not any(reach(G,s).intersection(ends) for s in starts)
        assert not any(sep([e]) for e in residual)
        cuts=0
        for L in combinations(sorted(residual),2):
            if sep(L):
                labels=[{i for i,(a,b) in enumerate(L) if a in Z} for Z in reach_sets]
                assert not labels[0]<=labels[1] and not labels[1]<=labels[0]
                cuts+=1
        assert cuts
        print('old linkage',Q,'residual relation',relation,'min cuts',cuts)

if __name__=='__main__':
    trial()
