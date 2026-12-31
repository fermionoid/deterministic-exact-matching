"""Exact small checks of hard_budget sections 3.2-3.3 and 6.

The cut constants force enormous inputs. These tests exercise the structural
identities at unit scale rather than materializing the constants.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from random import Random
from collections import Counter, defaultdict

rng = Random(1802317)
stats = Counter()


@lru_cache(None)
def pairings(points):
    if not points:
        return ((),)
    a = points[0]
    return tuple(((a, b),) + rest for j, b in enumerate(points[1:], 1)
                 for rest in pairings(points[1:j] + points[j+1:]))


def crosses(edge, S):
    return (edge[0] in S) != (edge[1] in S)


def cost(M, data):
    return sum(data[e] for e in M)


def check_energy():
    # Both positive and negative certificate trees may be arbitrary, even crossing.
    for n in [4, 6, 8, 10]:
        V = tuple(range(n))
        raw = pairings(V)
        all_edges = list(combinations(V, 2))
        for _ in range(75):
            cuts = []
            for sign in [-1, 1]:
                for i in range(rng.randrange(2, 10)):
                    S = frozenset(rng.sample(V, 2*rng.randrange(n//2)+1))
                    cuts.append((S, rng.randint(1, 25), sign))
            h = {i: sum(z for S, z, _s in cuts if i in S)+rng.randint(0, 20)
                 for i in V}
            u = max(h[i]+sum(z for S, z, _s in cuts if i in S) for i in V)
            edge_slack = {e: sum(h[v] for v in e) -
                          sum(z for S, z, _s in cuts if crosses(e, S))
                          for e in all_edges}
            y = {e: rng.randint(0, edge_slack[e]) +
                 sum(z for S, z, s in cuts if s > 0 and crosses(e, S))
                 for e in all_edges}
            N = rng.choice(raw)[1:]
            def B(S):
                return sum(h[i] for i in S)-sum(z for T,z,_s in cuts if len(T & set(S))%2)
            def J(S):
                M = [e for e in N if set(e) <= set(S)]
                return sum(edge_slack[e] for e in M) + sum(
                    z*2*(sum(crosses(e, T) for e in M)//2) for T,z,_s in cuts)
            U = set(rng.sample(V, rng.randrange(n+1)))
            r = {e:edge_slack[e] for e in N}
            for S,z,_s in cuts:
                edges = [e for e in N if crosses(e, S)]
                if edges:
                    adj = [e for e in edges if set(e) <= U]
                    free = rng.choice(adj or edges)
                    for e in edges:
                        if e != free:
                            r[e] += z
            assert sum(r.values()) <= B(V)+4*u
            assert sum(r[e] for e in N if set(e) <= U) <= J(U)
            for i in range(12):
                M = rng.choice(raw)
                dropped = sum(r[e] for e in N if e not in M)
                assert abs(cost(M, y)-cost(N, y)) <= 2*dropped+4*u
                S = set(rng.sample(V, rng.randrange(n+1)))
                assert abs(J(S)-B(S)) <= u*(sum(crosses(e, S) for e in N)+2)
                stats['edge and set inequalities'] += 1


def group_by_mask(V, tree, pool):
    return {(S, e):[M for M in pool if e in M]
            for S in tree if S != V for e in combinations(sorted(V), 2)
            if crosses(e,S) and any(e in M for M in pool)}


def hull_choice(points, goal):
    # Return the cheapest convex combination of at most two choices at y >= goal.
    choices = [(F(x),F(y),((x,y),)) for x,y in points if y>=goal]
    for (x0,y0),(x1,y1) in combinations(sorted(points,key=lambda p:p[1]), 2):
        if y0 < goal < y1:
            w = F(goal-y0, y1-y0)
            choices.append((x0+(x1-x0)*w, F(goal), ((x0,y0),(x1,y1))))
    return min(choices)


def choose_together(options, bound):
    # Extreme points of a box with one additional inequality.
    best = None
    for free in range(-1,len(options)):
        if free >= 0 and len(options[free])==1:
            continue
        for fixed in product(*(p for j,p in enumerate(options) if j!=free)):
            x = sum(a for a,b in fixed)
            y = sum(b for a,b in fixed)
            if x > bound and free < 0:
                continue
            if free < 0:
                cand = (F(y), y, x)
            else:
                ((x0,y0),(x1,y1)) = sorted(options[free])
                if not x0<bound-x<x1:
                    continue
                w = F(bound-x-x0, x1-x0)
                cand = (y+y0+w*(y1-y0), y+y0, x+x0)
            best = max(best,cand) if best is not None else cand
    return best


def exercise_tree(n, sizes):
    vertices = frozenset(range(n))
    mats = pairings(tuple(range(n)))
    for iteration in range(22):
        ids = rng.sample(range(n), n)
        tree = [vertices]+[frozenset(ids[i:i+s]) for i,s in sizes]
        assert all(len(S)%2 for S in tree[1:])
        parent = {S:min((T for T in tree if S<T),key=len) for S in tree[1:]}
        graph_edges = list(combinations(range(n),2))
        x = {e:rng.randint(-25,35) for e in graph_edges}
        y = {e:rng.randint(-8,8) for e in graph_edges}
        pool = [M for M in mats if all(sum(crosses(e,S) for e in M)==1 for S in tree[1:])]
        labels = group_by_mask(vertices,tree,pool)
        sides = {}
        for (S,e), sub in labels.items():
            inner = {tuple(f for f in M if set(f)<=S) for M in sub}
            outer = {tuple(f for f in M if not (set(f) & S)) for M in sub}
            assert len(inner)*len(outer)==len(sub)
            for T,alts in [(S,inner),(vertices-S,outer)]:
                points = {(cost(Q,x),cost(Q,y)) for Q in alts}
                low = min(b for a,b in points)
                high = max(b for a,b in points)
                sides[T,e] = points,low,high
            stats['independent inside/outside labels'] += 1
        for _ in range(25):
            M = rng.choice(pool)
            xi = rng.choice([1,3,6,12,21,28,39])
            outgoing = set()
            both = False
            for S in tree[1:]:
                e = next(e for e in M if crosses(e,S))
                _,l0,h0 = sides[S,e]
                _,l1,h1 = sides[vertices-S,e]
                if h0-l0>xi:
                    outgoing.add(parent[S])
                if h1-l1>xi:
                    outgoing.add(S)
                if h0-l0>xi and h1-l1>xi:
                    both = True
                    width = max(cost(J,y) for J in pool)-min(cost(J,y) for J in pool)
                    assert h0-l0+h1-l1<=width
            if both:
                stats['two large directions'] += 1
                continue
            X = rng.choice([s for s in tree if s not in outgoing])
            bags = [S for S in tree[1:] if parent[S]==X]
            if X != vertices:
                bags.append(vertices-X)
                stats['non-root center'] += 1
            bags.extend(frozenset([i]) for i in X if not any(i in B for B in bags))
            chosen = set()
            combos = []
            for S in bags:
                e, = [e for e in M if crosses(e,S)]
                chosen.add(e)
                if len(S)>1:
                    points,lo,hi = sides[S,e]
                    assert hi-lo<=xi
                    original = [f for f in M if set(f)<=S]
                    value = cost(original,y)
                    step = F(xi,n+1)
                    goal = lo+step*((value-lo)//step)
                    a,b,opts = hull_choice(points,goal)
                    assert a <= cost(original,x) and b>=value-step
                    combos.append((a,b,opts))
                    stats['genuinely fractional bag'] += (len(opts)>1)
            cx = sum(a for a,b,opts in combos)
            cy = sum(b for a,b,opts in combos)
            assert cx+cost(chosen,x)<=cost(M,x)
            assert cy+cost(chosen,y)>=cost(M,y)-xi
            value0,value1,cost1 = choose_together([t[2] for t in combos], cx)
            assert value0>=cy and value1>=cy-xi and cost1<=cx
            assert any(set(chosen)<=set(J) and cost(J,x)<=cost1+cost(chosen,x)
                       and cost(J,y)>=value1+cost(chosen,y) for J in pool)
            stats['joint rounding'] += 1


if __name__=='__main__':
    check_energy()
    exercise_tree(8,[(0,3),(3,3)])
    exercise_tree(8,[(0,7),(0,5),(0,3)])
    exercise_tree(10,[(0,9),(0,7),(0,3),(3,3)])
    exercise_tree(10,[(0,3),(3,3),(6,3)])
    exercise_tree(12,[(0,11),(0,9),(0,7),(0,5),(0,3)])
    print(dict(stats))
