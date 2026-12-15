"""Finite lemma for four cyclic tracks, proof notes section 39.

Each junction is a node. Each arc follows one track to its next junction.
On track i the prefix at a junction with j>i is the template parameter,
and on j the prefix there is zero.  Adding one on the arc through the
cut makes each track have residue one. These normalizations preserve the
label of every closed walk. Test all simple cycles and disjoint odd pairs.
"""

from collections import Counter
from itertools import product


def arcs(low_reverse, high_reverse, twice, twisted, offsets, nested=False):
    graph = {}
    for i in range(4):
        low = sorted(range(i), reverse=low_reverse)
        high = sorted(range(i+1, 4), reverse=high_reverse)
        seq = []
        for lap in range(1+twice):
            order = low + high
            if nested:
                order = high + low
                if lap:
                    order = order[::-1]
            for j in order:
                junction = (min(i, j), max(i, j), lap ^ (twisted and j < i))
                seq.append((junction, offsets[lap] if i < j else 0))
        for t, (x, a) in enumerate(seq):
            y, b = seq[(t+1) % len(seq)]
            graph.setdefault(x, []).append((y, (b-a+(t+1 == len(seq))) % 4))
    assert all(len(a) == 2 for a in graph.values())
    return graph


def cycles(graph, path, value):
    for v, w in graph[path[-1]]:
        if v == path[0]:
            yield (value + w) % 4, frozenset(path)
        elif v > path[0] and v not in path:
            yield from cycles(graph, path + (v,), value+w)


def check():
    counts = Counter()
    for lo, hi in product((0, 1), repeat=2):
        types = [(0, 0, False), (1, 0, False), (1, 1, False)]
        if not lo and not hi:
            types.append((1, 1, True))
        for two, flip, nested in types:
            for a in product(range(4), repeat=1+two):
                g = arcs(lo, hi, two, flip, a, nested)
                case = 2 if nested else two
                all_cycles = [c for root in g for c in cycles(g, (root,), 0)]
                if any(w == 2 for w, _ in all_cycles):
                    counts[case, 'single'] += 1
                    continue
                assert any(w == w2 and w % 2 and p.isdisjoint(q)
                           for w, p in all_cycles for w2, q in all_cycles), (
                               lo, hi, two, flip, a, nested)
                counts[case, 'pair'] += 1
    print(counts)


if __name__ == '__main__':
    check()
