"""Check transfer_cost.py against direct Pfaffian and determinant expansion."""
from collections import Counter
from itertools import combinations, product
from random import Random

from transfer_cost import PRIME, coefficient, eliminate, evaluate
from layered import contract, layered_flow


def expansion(left, right, choices, d, bipartite):
    """Signed matching expansion truncated only above the requested degree."""
    data = [0]*(d+1)

    def visit(rows, cols, w, value):
        if not rows:
            data[w] = (data[w]+value) % PRIME
            return
        x = rows[0]
        for k, y in enumerate(cols if bipartite else rows[1:]):
            for z, label in choices.get((x, y), ()):
                if w+z > d:
                    continue
                a = rows[1:] if bipartite else rows[1:k+1]+rows[k+2:]
                b = cols[:k]+cols[k+1:] if bipartite else ()
                visit(a, b, w+z, value*label*(-1)**k)

    visit(left, right, 0, 1)
    return data


def verify(n, s, t, E, values, d, bipartite):
    choices = {}
    for (a, b, cost), x in zip(E, values):
        key = (a, b) if bipartite else tuple(sorted((a, b)))
        choices.setdefault(key, []).append((cost, x))
    base = tuple(range(n))
    c = expansion(base, base, choices, d, bipartite)
    if not c[0]:
        return Counter(singular=1)
    mats = [coefficient(n, s, t, E, i, values, bipartite=bipartite) for i in range(d+1)]
    targets = set()
    for i, j in product(range(s), range(t)):
        if bipartite:
            rows, cols = base+(n+i,), base+(n+j,)
        else:
            rows, cols = base+(n+i, n+s+j), ()
        a = expansion(rows, cols, choices, d, bipartite)
        for k in range(d+1):
            assert a[k] == sum(c[l]*mats[k-l][i][j] for l in range(k+1)) % PRIME
        # A separate unsigned search computes actual attainable sums.
        support = set()

        def recur(r, z, total):
            if not r:
                support.add(total)
                return
            for k, b in enumerate(z if bipartite else r[1:]):
                for w, _ in choices.get((r[0], b), ()):
                    if total+w <= d:
                        if bipartite:
                            recur(r[1:], z[:k]+z[k+1:], total+w)
                        else:
                            recur(r[1:k+1]+r[k+2:], (), total+w)

        recur(rows, cols, 0)
        targets.update(support)
    stats = Counter(instances=1, identities=s*t*(d+1))
    for k, b in enumerate(mats):
        rank = eliminate(b)[0]
        bound = (1 if bipartite else 2)*k*k
        if k not in targets:
            assert rank <= bound, (n, E, k, rank, bound)
            stats["negative_targets"] += 1
        if rank > bound:
            stats["rank_certifies"] += 1
    return stats


def run():
    rng = Random(56)
    for bip in (True, False):
        count = Counter()
        for it in range(160):
            n = it % 5 if bip else 2*(it % 4)
            s, t = rng.randint(1, 6), rng.randint(1, 6)
            if bip:
                base = [(i, i, 0) for i in range(n)]
                pairs = list(product(range(n+s), range(n+t)))
            else:
                base = [(i, i+1, 0) for i in range(0, n, 2)]
                pairs = list(combinations(range(n+s+t), 2))
            edges = base+[(u, v, rng.choice([0, 0, 1, 2, 4]))
                          for u, v in pairs if rng.random() < .35]
            edges.extend((*rng.choice(pairs), rng.randint(0, 4)) for _ in range(2))
            values = [rng.randrange(1, PRIME) for _ in edges]
            count.update(verify(n, s, t, edges, values, 4, bip))
            if bip:
                _, arcs = contract(n, s, t, edges)
                flow = len(layered_flow(n, s, t, arcs, 1)[0])
                rank = evaluate(n, s, t, edges, 1, values, bipartite=True)[0]
                assert rank <= flow
                count["one_rank_matches"] += int(rank == flow)
        print("Bipartite" if bip else "General", dict(count))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    run()
