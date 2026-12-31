"""Bounded-cut union recurrence of sections 126-127, with witnesses.

reference_edges contains pairs of vertex numbers, possibly repeated.  Costs
belong to the input edges only. A cap smaller than a guaranteed bound gives
a one-sided test. With cap=len(reference_edges), the result is exhaustive.
"""
from itertools import combinations
from random import Random
from spine_residue import reference


def small_cuts(n, ref, cap):
    """Enumerate all unions of components after up to cap edge deletions."""
    if cap < 0:
        raise ValueError("negative bound")
    found = set()
    for i in range(min(cap, len(ref))+1):
        for deleted in combinations(range(len(ref)), i):
            deleted = set(deleted)
            adj = [[] for _ in range(n)]
            for j, (u, v) in enumerate(ref):
                if j not in deleted:
                    adj[u].append(v)
                    adj[v].append(u)
            seen = set()
            choices = [0]
            for v in range(n):
                if v in seen:
                    continue
                queue = [v]
                seen.add(v)
                comp = 0
                for u in queue:
                    comp |= 1 << u
                    for t in adj[u]:
                        if t not in seen:
                            queue.append(t)
                            seen.add(t)
                choices += [x | comp for x in choices]
            # The boundary of each choice is a subset of the deleted edges.
            found.update(choices)
    return found


def solve(n, edges, q, ref, cap, sides=None, budget=0):
    if n < 0 or q < 1 or budget < 0:
        raise ValueError("invalid parameter")
    if sides is not None and len(sides) != n:
        raise ValueError("missing sides")
    if n % 2:
        return {}
    if not n:
        return {0: ()}
    size = lambda mask: bin(mask).count("1")
    dp = {u: {} for u in small_cuts(n, ref, cap) if u and size(u) % 2 == 0}
    for i, (u, v, cost) in enumerate(edges):
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError("expected loopless edge")
        pair = (1 << u) | (1 << v)
        b = int(sides is not None and sides[u] == sides[v])
        if b <= budget and pair in dp:
            dp[pair][(cost % q, b)] = (i,)
    by_size = sorted(dp, key=size)
    for mask in by_size:
        if size(mask) == 2:
            continue
        for u in by_size:
            if size(u)*2 > size(mask):
                break
            if u & ~mask or not dp[u]:
                continue
            v = u ^ mask
            if v not in dp or not dp[v]:
                continue
            for (s, b), left in dp[u].items():
                for (t, c), right in dp[v].items():
                    if b+c <= budget:
                        dp[mask].setdefault(((s+t) % q, b+c), left+right)
    return {s: sol for (s, _), sol in dp[(1 << n)-1].items()}


def decide(n, edges, q, target, ref, cap, sides=None, budget=0):
    """Never treat an unproved small cap as a negative certificate."""
    result = solve(n, edges, q, ref, cap, sides, budget)
    if target % q in result:
        return "YES", result[target % q]
    if n % 2 or cap >= len(ref):
        return "NO", None
    return "UNKNOWN", None


def verify():
    rng = Random(92047)
    hits = 0
    for rep in range(300):
        n = 2*rng.randrange(1, 6)
        q = rng.randrange(1, 13)
        sides = [v % 2 for v in range(n)]
        budget = rng.randrange(3)
        tree = [(i, rng.randrange(i)) for i in range(1, n//2)]
        deg = [0]*(n//2)
        ref = []
        for i, j in tree:
            ref += [(2*i, 2*j+1), (2*j, 2*i+1)]
            deg[i] += 1
            deg[j] += 1
        for i in range(n//2):
            ref += [(2*i, 2*i+1)]*(max(deg)+1-deg[i])
        edges = [(u, v, rng.randint(-75, 75)) for u, v in sorted(set(ref))]
        for u in range(n):
            for v in range(u):
                if rng.random() < 0.43:
                    edges.append((u, v, rng.randint(-2**70, 2**70)))
        cap = rng.randrange(0, 5)
        cuts = small_cuts(n, ref, cap)
        assert cuts == {m for m in range(1 << n) if sum(
            ((m >> u) ^ (m >> v)) & 1 for u, v in ref) <= cap}
        truth = reference(n, edges, q, sides, budget)
        for witness_graph, bound in [(ref, cap), ([], 0)]:
            answer = solve(n, edges, q, witness_graph, bound, sides, budget)
            assert answer.keys() <= truth
            for s, sol in answer.items():
                assert sorted(v for i in sol for v in edges[i][:2]) == list(range(n))
                assert sum(edges[i][2] for i in sol) % q == s
                assert sum(sides[edges[i][0]] == sides[edges[i][1]] for i in sol) <= budget
            if not witness_graph:
                assert answer.keys() == truth
            else:
                hits += int(answer.keys() == truth)
    print("300 cases: cuts, witnesses and exhaustive recurrence passed")
    print("small random caps sufficed on", hits, "of 300")
    path = [(0, 1), (1, 2), (2, 3)]
    fixed = [(0, 1, 1), (2, 3, 0)]
    assert decide(4, fixed, 3, 1, path, 0)[0] == "UNKNOWN"
    assert decide(4, fixed, 3, 1, path, 1)[0] == "YES"
    assert decide(4, fixed, 3, 2, path, 3)[0] == "NO"


if __name__ == "__main__":
    verify()
