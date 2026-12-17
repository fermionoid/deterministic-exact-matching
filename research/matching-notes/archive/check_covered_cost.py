"""Finite tests of the two explicit state restrictions; no Ramsey computation."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

from check_paired_intervals import enumerate_perfect
from covered_cost import optimal


def experiment():
    rand = Random(21224657)
    summary = Counter()
    force_hist = Counter()

    def verify(n, edges, q, kind, bound, expected, all_pm, labels):
        got = optimal(n, edges, q, **kind)
        summary['tables'] += 1
        for s, (c, ids) in got.items():
            assert tuple(sorted(ids)) in all_pm
            assert s == sum(edges[e][2] for e in ids) % q
            assert c == sum(edges[e][3] for e in ids) >= expected[s]
            summary['states'] += 1
        if bound:
            assert {s: t[0] for s,t in got.items()} == expected
        elif {s: t[0] for s,t in got.items()} == expected:
            summary['full_at_smaller'] += 1
        else:
            summary['miss_at_smaller'] += 1

    for r in range(1200):
        n = 2*rand.randrange(7)
        q = rand.choice((1, 2, 3, 4, 5, 6, 8, 12, 103))
        pot = [Fraction(rand.randrange(-20, 21), rand.randrange(1, 8)) for _ in range(n)]
        if r % 2:
            typ = 'paths'
            ref = [(i, i+1) for i in range(n-1)
                   if rand.randrange(6)]
        else:
            typ = 'covered'
            ref = []
            for j in range(1+rand.randrange(4)):
                row = list(range(n))
                rand.shuffle(row)
                ref += [tuple(sorted(pair)) for pair in zip(row[::2],row[1::2])]
        physical = list(dict.fromkeys(ref))
        edges = []
        for u,v in physical:
            edges.append((u,v,rand.randrange(-90,102),pot[u]+pot[v]))
        for u,v in combinations(range(n), 2):
            if rand.randrange(6) < 2:
                penalty = rand.randrange(15)
                if typ == 'paths' and rand.randrange(3) == 1:
                    penalty = -penalty
                edges.append((u,v,rand.randrange(-80,112),pot[u]+pot[v]+penalty))
        if edges and r % 9 == 1:
            u,v,y,c = rand.choice(edges)
            edges.append((u,v,(1 << 120)+y,c+(1 << 128)))
        attr = [e[:3] for e in edges]
        pm = {tuple(sorted(x)) for x in enumerate_perfect(n, attr)}
        summary[typ] += 1
        summary['perfect_matchings'] += len(pm)
        expect = {}
        groups = {}
        for ids in pm:
            label = sum(edges[e][2] for e in ids) % q
            c = sum(edges[e][3] for e in ids)
            expect[label] = min(c, expect.get(label, c))
            groups.setdefault(label, []).append(ids)
        for group in groups.values():
            m = set(group[0])
            s = set.intersection(*map(set,group))
            forbidden = [m-set(y) for y in pm if not s.issubset(y)]
            k = next(k for k in range(len(s)+1) if
                     any(all(t.intersection(pins) for t in forbidden)
                         for pins in combinations(m,k)))
            if len(group) > 1:
                force_hist[k] += 1
        if typ == 'paths':
            specs = ({'intervals':n//2}, {'intervals':rand.randrange(1, 4)})
        else:
            specs = ({'cut':(ref,len(ref))}, {'cut':(ref,rand.randrange(4))})
        for j, opt in enumerate(specs):
            verify(n, edges, q, opt, j == 0, expect, pm, groups)
    print(dict(sorted(summary.items())))
    print('minimum pins for non-singleton groups', dict(sorted(force_hist.items())))


if __name__ == '__main__':
    experiment()
