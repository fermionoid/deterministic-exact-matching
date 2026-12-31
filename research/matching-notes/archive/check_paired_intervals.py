"""Small direct tests for mod_force.md. No estimate of the Ramsey constants."""

from collections import Counter
from itertools import combinations, chain
from random import Random

from paired_intervals import table


def enumerate_perfect(n, edges):
    incident = [[] for _ in range(n)]
    for i, (a, b, _) in enumerate(edges):
        incident[a].append((i, b))
        incident[b].append((i, a))

    def visit(left, picked):
        if not left:
            yield picked
            return
        a = min(left)
        for i, b in incident[a]:
            if b in left:
                yield from visit(left - {a, b}, picked + (i,))

    return visit(set(range(n)), ())


def cost(edges, pm):
    return sum(edges[i][2] for i in pm)


def forcing(compressed, labels):
    """First |labels| edges form the matching to be forced."""
    p = len(labels)
    ref = set(range(p))
    others = []
    for pm in enumerate_perfect(2*p, compressed):
        changed = ref.difference(pm)
        if changed:
            others.append(changed)
    for r in range(p+1):
        for pins in combinations(ref, r):
            if all(s.intersection(pins) for s in others):
                return r
    raise AssertionError


def compress(paths, edges, pm):
    num_path = sum(len(path)-1 for path in paths)
    chords = sorted(i for i in pm if i >= num_path)
    retained = {v: 2*j+side for j, i in enumerate(chords)
                for side, v in enumerate(edges[i][:2])}
    out = [(2*j, 2*j+1, edges[i][2]) for j, i in enumerate(chords)]
    base = 0
    offset = 0
    for path in paths:
        keep = [j for j, v in enumerate(path) if v in retained]
        positions = [-1] + keep + [len(path)]
        for a, b in zip(positions, positions[1:]):
            assert (b - a) % 2
            internal = sum(edges[offset+l][2] for l in range(a+1, b-1, 2))
            base += internal
            if a >= 0 and b < len(path):
                both = sum(edges[offset+l][2] for l in range(a, b, 2))
                out.append((retained[path[a]], retained[path[b]], both-internal))
        offset += len(path)-1
    assert base + cost(out, range(len(chords))) == cost(edges, pm)
    return out, chords


def check(paths, edges, q, acc):
    n = sum(map(len, paths))
    first = n-len(paths)
    witness = {}
    for pm in enumerate_perfect(n, edges):
        r = cost(edges, pm) % q
        k = sum(i >= first for i in pm)
        if r not in witness or witness[r][0] > k:
            witness[r] = (k, pm)
    required = Counter()
    for r, (k, pm) in witness.items():
        compressed, labels = compress(paths, edges, pm)
        assert len(labels) == k
        counts = Counter(cost(compressed, z) % q
                         for z in enumerate_perfect(2*k, compressed))
        assert counts[cost(compressed, range(k)) % q] == 1
        tau = forcing(compressed, labels)
        required[r] = min(2*tau + 2*len(paths) + 2, n//2)
        acc[("forcing", tau)] += 1
    last = set()
    for cap in range(n//2+1):
        sol = table(n, edges, q, cap)
        assert last <= sol.keys() <= witness.keys()
        for r, pm in sol.items():
            assert sorted(chain.from_iterable(edges[i][:2] for i in pm)) == list(range(n))
            assert cost(edges, pm) % q == r
            if r not in last:
                acc[("first_cap", cap)] += 1
        assert all(bound > cap or r in sol for r, bound in required.items())
        last = set(sol)
        acc["tables"] += 1
    assert last == witness.keys()
    acc["examples"] += 1


def main():
    acc = Counter()
    assert table(0, [], 3, 0) == {0: ()}
    assert not table(1, [], 2, 1)
    for n in (2, 4, 6):
        path = [(a, a+1, (-1)**a*(a+1)) for a in range(n-1)]
        rest = [(a, b, 5*a-7*b) for a in range(n) for b in range(a+2, n)]
        for mask in range(1 << len(rest)):
            edges = path + [e for i, e in enumerate(rest) if mask & (1 << i)]
            for q in (2, 3, 6, 7):
                check([list(range(n))], edges, q, acc)
    rng = Random(821701)
    for _ in range(530):
        n = 2*rng.randrange(1, 7)
        cuts = sorted(rng.sample(range(1,n), rng.randrange(min(n, 5))))
        paths = [list(range(a,b)) for a,b in zip([0]+cuts, cuts+[n])]
        def w():
            return rng.randint(-30,30) * 2**rng.randrange(0,150) + rng.randint(-9,9)
        edges = [(a,b,w()) for path in paths for a,b in zip(path,path[1:])]
        for _ in range(rng.randrange(2*n, 3*n+1)):
            a,b = rng.sample(range(n), 2)
            edges.append((a,b,w()))
        check(paths,edges,rng.choice((1,2,3,4,5,6,9,12,15,31)),acc)
    print(dict(acc))


if __name__ == "__main__":
    main()
