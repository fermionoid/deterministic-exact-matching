"""Find two local path modes and a missing odd mode for separating cuts."""
from itertools import combinations
from functools import lru_cache

def powers(s):
    yield 0
    u = s
    while u:
        yield u
        u = (u-1)&s

def table(n,edges):
    adj = [0]*n
    for i,j in edges:
        adj[i] |= 1<<j; adj[j] |= 1<<i
    m = 1<<n
    T = [False]*m
    T[0] = True
    for s in range(1,m):
        x = s & -s
        z = s & adj[x.bit_length()-1]
        while z:
            v = z&-z; z-=v
            if T[s^v^x]:
                T[s] = True
                break
    return T

def allsets(L):
    for k in range(len(L)+1):
        yield from combinations(L,k)

def bits(s):
    return tuple(i for i in range(s.bit_length()) if s>>i&1)

def candidates(n,side):
    full = (1<<n)-1
    ends = 1+(1<<(n-1))
    used = ends if side=='A' else 0
    edges = [(i,i+1) for i in range(1 if used else 0,n-1,2)]
    assert len(edges)==(n//2)-(1 if used else 0)
    other = [e for e in combinations(range(n),2) if e not in edges]
    for extra in allsets(other):
        T = table(n, edges+list(extra))
        if used and T[full]:
            continue
        # Store as mask of allowed nonempty proper selected sets.
        allowed = 0
        for s in range(1,full):
            if T[full^s] or (used and not (s&ends) and T[full^s^ends]):
                allowed |= 1<<s
        pts = (0,ends) if used else (0,)
        # A: l and r can always be joined to x. A singleton j uses
        # such a neighbor if one end is available after deleting j.
        exposable = []
        for i in range(n):
            free = full ^ (1<<i)
            if used and any(not s&(1<<i) and T[free^s] for s in (1, 1<<(n-1))):
                continue
            # At a single selected cross, A ports unavailable, all
            # other module vertices matched internally. x to terminal.
            if used and (1<<i)&ends:
                continue
            exposable.append(sum(1<<j for j in range(n)
                if (free & (1<<j)) and j not in bits(used) and T[free^used^(1<<j)]))
        if not all(exposable):
            continue
        seen = []
        for neighbors in sorted(powers(full^used),key=lambda M:len(bits(M))):
            if all(neighbors & t for t in exposable) and all((s&neighbors)!=s for s in seen):
                seen.append(neighbors)
                yield allowed, neighbors | used, edges+list(extra)

def search(n):
    A = {}
    B = {}
    for a,x,E in candidates(n,'A'):
        A.setdefault((a,x),E)
    print('A',len(A),flush=True)
    for a,x,E in candidates(n,'B'):
        B.setdefault((a,x),E)
    print('B',len(B),flush=True)
    for (a,x),E in A.items():
        for (b,y),F in B.items():
            if a&b or x&y:
                continue
            print('candidate',n,bits(x),E,bits(y),F,flush=True)
            return
    print('nothing',n)

if __name__ == '__main__':
    search(6)
