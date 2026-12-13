"""Two rigid factorizations and an indispensable degree-d binomial.

Python 3.10+, standard library only. With --csv PATH export the 5-regular
simple example and both proper colorings as u,v,plus,minus (zero based).
"""

import argparse
import csv
from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def link(u, v):
    assert u != v
    return (min(u, v), max(u, v))


def core(d):
    """a_i=i, b_i=d+i, x=2d, y=2d+1."""
    assert d >= 3
    return {link(u, v) for i in range(d)
            for u, v in ((i, (i + 1) % d), (i, d+i), (2*d, d+i), (2*d+1, d+i))}


def families(d):
    def factor(i, sign):
        j = (i+1) % d
        s, t = (i, j) if sign == 1 else (j, i)
        return frozenset([link(i, j), link(2*d, d+s), link(2*d+1, d+t)]
                         + [link(k, d+k) for k in range(d) if k not in (i, j)])
    return tuple(tuple(factor(i, sign) for i in range(d)) for sign in (1, -1))


def enumerate_pm(vertices, edges):
    if not vertices:
        yield frozenset()
        return
    # Branch at the vertex with the fewest available neighbors, ignoring labels.
    def choices(v):
        return [u for u in vertices - {v} if link(u, v) in edges]
    v = min(vertices, key=lambda w: len(choices(w)))
    for u in choices(v):
        for rest in enumerate_pm(vertices - {v, u}, edges):
            yield rest | {link(u, v)}


def count_fiber(matchings, multiplicities):
    """Independently count all unordered factorizations of this multigraph."""
    edges = sorted(multiplicities)
    columns = [tuple(i for i, e in enumerate(edges) if e in m) for m in matchings]

    @lru_cache(None)
    def count(first, remaining):
        if not any(remaining):
            return 1
        total = 0
        for i in range(first, len(columns)):
            if all(remaining[j] for j in columns[i]):
                r = list(remaining)
                for j in columns[i]:
                    r[j] -= 1
                total += count(i, tuple(r))
        return total

    return count(0, tuple(multiplicities[e] for e in edges))


def saturated_matchings(required, edges):
    """Enumerate matchings covering the required vertices of the subcubic graph.

    All edges in this example have a required endpoint. An optional endpoint
    can be left unmatched, but never available again after it is matched.
    """
    assert all(required.intersection(e) for e in edges)
    if not required:
        yield frozenset()
        return
    u = min(required, key=lambda x: sum(x in e for e in edges))
    for e in edges:
        if u in e:
            rest = {f for f in edges if not set(e).intersection(f)}
            for m in saturated_matchings(required.difference(e), rest):
                yield m | {e}


def verify_planar(d):
    """Check the subcubic construction with a path in place of the hub."""
    p = lambda i: 2*d + i
    edges = {link(i, (i+1) % d) for i in range(d)}
    edges |= {link(i, d+i) for i in range(d)}
    edges |= {link(d+i, p(2*i)) for i in range(d)}
    edges |= {link(p(i), p(i+1)) for i in range(2*d-2)}
    assert max(Counter(v for e in edges for v in e).values()) == 3
    required = set(range(d)) | set(range(p(0), p(2*d-1)))
    sat = [m for m in saturated_matchings(required, edges) if len(m) == 2*d-1]
    assert len(set(sat)) == len(sat) == 2*d
    groups = ([], [])
    for m in sat:
        i, = (i for i in range(d) if link(i, (i+1) % d) in m)
        j, = (j for j in range(d) if link(d+j, p(2*j)) in m)
        assert j in (i, (i+1) % d)
        groups[int(i != j)].append(m)
    a, b = (Counter(e for m in group for e in m) for group in groups)
    assert a == b
    if d <= 8:
        assert count_fiber(sat, a) == 2
    bags = []
    for i in range(d):
        bags.append({0, i, d+i, p(2*i)})
        if i < d-1:
            bags.extend([{0, i, p(2*i), p(2*i+1)},
                         {0, i, p(2*i+1), p(2*i+2)},
                         {0, i, i+1, p(2*i+2)}])
    assert all(any(set(e) <= bag for bag in bags) for e in edges)
    for v in range(4*d-1):
        seen = [j for j, bag in enumerate(bags) if v in bag]
        assert len(seen) == max(seen)-min(seen)+1


def one_cycle(m, n):
    rest = set(m ^ n)
    seen = set(rest.pop())
    while rest:
        touching = {e for e in rest if seen.intersection(e)}
        if not touching:
            return False
        rest -= touching
        seen.update(*touching)
    return True


def verify_gain(d):
    """Actually realize the 0/1 instance and check all pairs, including zeros."""
    w = {link(2*d, d+i): i for i in range(d)}
    w.update({link(i, (i+1) % d): d-1-i for i in range(d)})
    paths, red, last = {}, set(), 2*d+2
    for e in sorted(core(d)):
        h = w.get(e, 0)
        end = last+max(2*h-2, 0)
        v = [e[0], *range(last, end), e[1]]
        last = end
        paths[e] = [link(a, b) for a, b in zip(v, v[1:])]
        if h:
            red.update(paths[e][::2])

    def lift(m):
        return frozenset(f for e, path in paths.items() for f in path[int(e not in m)::2])
    a, b = families(d)
    lifted = list(map(lift, a+b))
    assert all(sorted(i for e in m for i in e) == list(range(last)) for m in lifted)
    assert Counter(e for m in lifted[:d] for e in m) == Counter(e for m in lifted[d:] for e in m)
    weights = [len(red & m) for m in lifted]
    assert weights == [d-1]*d + [d]*(d-1) + [0]
    assert all(one_cycle(lifted[i], lifted[i+d]) for i in range(d))
    assert one_cycle(lifted[d], lifted[-1])
    gains = {abs(weights[i]-weights[j]) for i, j in combinations(range(2*d), 2)
             if one_cycle(lifted[i], lifted[j])}
    assert gains - {0} == {1, d-1, d}


def compact_expansion(d):
    """Replace each a_i by an odd clique with d external ports.

    For even d, a near-perfect matching is removed from the (d+1)-clique.
    For odd d nothing is removed. There is one external edge per port.
    """
    q = d if d % 2 else d+1
    # Original b_i=i, x=d, y=d+1. Cluster i starts at d+2+i*q.
    def at(i, j):
        return d + 2 + (i % d) * q + (j % q)

    ext = {}
    groups = []
    for i in range(d):
        groups.append(frozenset(at(i, j) for j in range(q)))
        ext[link(i, d)] = link(d+i, 2*d)
        ext[link(i, d+1)] = link(d+i, 2*d+1)
        ext[link(at(i, 1), at(i+1, 0))] = link(i, (i+1) % d)
        for j in range(2, d):
            ext[link(at(i, j), i)] = link(i, d+i)
    assert Counter(ext.values()) == Counter(e for m in families(d)[0] for e in m)

    def realize(factors):
        colors = {}
        for e in core(d):
            copies = sorted(uv for uv, projection in ext.items() if projection == e)
            demand = [c for c, matching in enumerate(factors) if e in matching]
            assert len(copies) == len(demand)
            colors.update(zip(copies, demand))
        for i in range(d):
            for j in range(d):
                port = at(i, j)
                color, = (colors[e] for e in ext if port in e)
                for t in range(1, q//2+1):
                    edge = link(at(i, j-t), at(i, j+t))
                    assert edge not in colors
                    colors[edge] = color
        return colors

    pairs = tuple(realize(family) for family in families(d))
    assert pairs[0].keys() == pairs[1].keys()
    order = d + 2 + d*q
    for colors, family in zip(pairs, families(d)):
        assert len(colors) == d * order // 2
        assert all(0 <= u < v < order for u, v in colors)
        for vertex in range(order):
            assert sorted(c for e, c in colors.items() if vertex in e) == list(range(d))
        for c in range(d):
            matching = {e for e in ext if colors[e] == c}
            assert frozenset(ext[e] for e in matching) == family[c]
            for group in groups:
                assert len(group) % 2 == 1
                cut = [e for e in ext if len(group.intersection(e)) == 1]
                assert len(cut) == d and sum(e in matching for e in cut) == 1
    return order, pairs


def verify(d):
    plus, minus = families(d)
    all_pm = list(enumerate_pm(set(range(2*d+2)), core(d)))
    assert len(set(all_pm)) == len(all_pm) == 2*d
    assert set(all_pm) == set(plus + minus)
    copies = Counter(e for m in plus for e in m)
    assert copies == Counter(e for m in minus for e in m)
    assert set(plus).isdisjoint(minus)
    assert set(copies) == core(d)
    assert all(copies[link(i, d+i)] == d-2 for i in range(d))
    assert all(sum(copies[e] for e in copies if i in e) == d for i in range(2*d+2))
    if d <= 10:
        assert count_fiber(all_pm, copies) == 2
    # A direct check using the cycle. One orientation per cycle edge.
    if d <= 14:
        valid = [bits for bits in product((0, 1), repeat=d)
                 if Counter(e for i, bit in enumerate(bits)
                            for e in (plus, minus)[bit][i]) == copies]
        assert valid == [(0,)*d, (1,)*d]
    order, pairs = compact_expansion(d)
    verify_planar(d)
    verify_gain(d)
    print(f"d={d:2}: {2*d} PM, simple graph |V|={order}, |E|={len(pairs[0])}, "
          "both colorings + planar face + 0/1 gains OK")
    return pairs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv")
    args = parser.parse_args()
    for d in range(3, 13):
        a, b = verify(d)
        if d == 5 and args.csv:
            with open(args.csv, "w", newline="") as out:
                writer = csv.writer(out, lineterminator="\n")
                writer.writerow(("u", "v", "plus", "minus"))
                writer.writerows((u, v, a[u, v], b[u, v]) for u, v in sorted(a))
