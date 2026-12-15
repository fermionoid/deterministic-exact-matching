"""Independent finite checks for round 89. Standard library only."""
from itertools import combinations, product
from ultra_check_89_cutsearch import cuts


def circle_test(k):
    n = 2*k-1
    adj = [1 << ((i+1)%n) for i in range(n)]
    by_k, _ = cuts(n,adj,k)
    by_prev, _ = cuts(n,adj,k-1)
    mask = by_k[1]
    old = by_prev[1]
    for i in range(n):
        p = i*n+(i+1)%n
        mask &= by_k[p]
        old &= by_prev[p]
    assert mask and not old
    feasible = {0}
    for h in range(1,n+1):
        # For this cycle the reached vertices are the clockwise interval.
        # Enumerate paths from each selected source with arbitrary assignment,
        # rejecting every path containing another selected source.
        for indices in combinations(range(n),h):
            left = sum(1 << i for i in indices)
            right = sum(1 << ((i+1)%n) for i in indices)
            def align(src, dst, used):
                if not src:
                    return not dst
                v = (src & -src).bit_length()-1
                rem = src ^ (1 << v)
                seen = used
                for t in range(n):
                    u = (v+t)%n
                    bit = 1<<u
                    if bit & (rem|seen):
                        break
                    seen |= bit
                    if dst & bit:
                        if align(rem, dst ^ bit, seen):
                            return True
                        break  # this sink must be covered
                return False
            if align(left,right,0):
                feasible.add(h)
                break
    assert feasible == set(range(k)) | {n}
    print("cycle", n, "tau", k, "feasible sizes", sorted(feasible))


def grid_test():
    # Row r is track i+r, column c is track j+c. The center is deleted.
    # Each row and each column has the same order as its parallel clones.
    for signs in product((-1,1),repeat=2):
        dr, dc = signs
        vertices = set(product((-1,0,1),repeat=2))-{(0,0)}
        def flood(start):
            reach = set(start)
            for _ in range(len(vertices)):
                reach |= vertices & ({(r+dr,c) for r,c in reach} |
                                     {(r,c+dc) for r,c in reach})
            return reach
        # First on i and last on j.
        assert (dr,0) in flood([(0,-dc)])
        # First on both. Can reach either clone's marked point.
        both = flood([(0,-dc),(-dr,0)])
        assert {(1,0),(-1,0),(0,1),(0,-1)} <= both
    print("all four oriented grids passed")


def partitions(k):
    # Assign anonymous vertex names to k first and then k last cut occurrences.
    # Quotient by relabeling via the order of first appearance.
    visited = 0
    good = [0]*(2*k+1)
    def gen(word, count):
        nonlocal visited
        if len(word)==2*k:
            visited += 1
            first,last=word[:k],word[k:]
            if any(i!=j and first[i]==last[j] for i in range(k) for j in range(k)):
                return
            if any(first.count(first[i])>=2 and last.count(last[i])>=2
                   for i in range(k)):
                return
            inject = [first[i] if first.count(first[i])==1 else last[i] for i in range(k)]
            assert len(set(inject))==k
            good[count] += 1
        else:
            for s in range(count+1):
                gen(word+(s,),max(s+1,count))
    gen((),0)
    assert min(t for t,v in enumerate(good) if v)==k
    print("k", k, "partitions",visited,"min vertices",k)


if __name__ == "__main__":
    grid_test()
    for k in range(2,6):
        partitions(k)
    for k in range(2,9):
        circle_test(k)

