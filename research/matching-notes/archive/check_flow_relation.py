"""Small explicit tests of extraction with prescribed source and sink or zero divergence."""
import random
from math import prod
from collections import Counter
from flow_relation import isolate, vertices, nx


def matchings(n, edges, omit=()):
    adj = [[] for _ in range(n)]
    for j, (a, b) in enumerate(edges):
        adj[a].append((b, j))
        adj[b].append((a, j))

    def grow(left):
        if not left:
            yield frozenset()
            return
        u = min(left)
        for v, j in adj[u]:
            if v in left:
                for m in grow(left - {u, v}):
                    yield m | {j}
    return list(grow(set(range(n)) - set(omit)))


def pf_sign(m, edges):
    seq = [x for e in sorted(m) for x in edges[e]]
    return (-1) ** sum(v < u for i, u in enumerate(seq) for v in seq[i + 1:])


def verify(n, edges, matches, m, stats, boundary=None, other=None):
    h, k = isolate(n, edges, m, boundary=boundary, other=other)
    assert 0 <= k <= n * n // 4
    for i in range(n // 2):
        div = [0] * n
        for (a, b), h_e in zip(edges, h):
            div[a] += h_e.get(i, 0)
            div[b] -= h_e.get(i, 0)
            assert all(0 <= t < n // 2 and c in (1, -1) for t, c in h_e.items())
        if not i and boundary:
            div[boundary[0]] -= 1
            div[boundary[1]] += 1
        assert not any(div)
    lowest = {}
    for f in matches:
        if all(h[e] for e in f):
            a = sum(min(h[e]) for e in f)
            assert a >= k
            if a == k:
                lowest[f] = pf_sign(f, edges) * prod(h[e][min(h[e])] for e in f)
    if other is None:
        assert set(lowest) == {m}
        stats["unit"] += 1
        stats["non-edge"] += int(set(boundary) not in [set(e) for e in edges])
    else:
        assert set(lowest) == {m, other} and sum(lowest.values()) == 0
        stats["zero"] += 1
    stats["all PMs inspected"] += len(matches)
    stats["largest exponent"] = max(k, stats["largest exponent"])


def run():
    rnd = random.Random(422115)
    stats = Counter()
    for n in [2, 4, 6, 8, 10, 12, 16, 20]:
        for _ in range(70):
            edges = []
            for i in range(rnd.randint(2, 5)):
                perm = rnd.sample(range(n), n)
                edges.extend(zip(perm[::2], perm[1::2]))
            if not nx.is_connected(nx.Graph(edges)):
                continue
            matches = matchings(n, edges)
            if len(matches) > 3200:
                continue
            stats["graphs"] += 1
            stats["nonbipartite"] += not nx.is_bipartite(nx.Graph(edges))
            stats["parallel"] += len(nx.Graph(edges).edges) < len(edges)
            for _ in range(4):
                m = rnd.choice(matches)
                u, v = rnd.sample(range(n), 2)
                if not matchings(n, edges, (u, v)):
                    u, v = rnd.choice(edges)
                verify(n, edges, matches, m, stats, boundary=(u, v))
                other = rnd.choice(matches)
                if other == m:
                    continue
                g = nx.Graph(edges[e] for e in m ^ other)
                a = nx.node_connected_component(g, min(g))
                f = m ^ {e for e in m ^ other if edges[e][0] in a}
                verify(n, edges, matches, m, stats, other=f)
    print(dict(stats))

if __name__ == "__main__":
    run()
