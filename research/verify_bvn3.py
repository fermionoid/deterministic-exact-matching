"""Small-graph sweep for bvn3.md. Also replay on larger signed examples."""
from collections import Counter
from itertools import product

from solid import edge_list, fractional_obstruction, layers, matchings
from verify_solid import bipartite
from verify_mod3 import independent_mod3


def sweep():
    """List every attainable relative residue vector in the image over F_3.

    Enumerating a basis of the *columns* on matchings avoids enumerating
    labels on edges no matching uses. A complement pair is counted once
    by requiring the non-reference value to be one.
    """
    for n, layer in enumerate(layers(8)):
        if n == 0 or n % 2:
            continue
        counts = Counter()
        for g in layer:
            e = edge_list(g)
            pm = list(matchings(n, e))
            if not pm or fractional_obstruction(g) is not None:
                continue
            counts["graphs"] += 1
            columns = [[(x >> j) & 1 for x in pm] for j in range(len(e))]
            diffs = [[(b-row[0]) % 3 for b in row] for row in columns]
            base = independent_mod3(diffs)
            counts["vectors"] += 3**len(base)
            # Generate the image by adding a basis vector zero, one or
            # two times. Each image vector is visited once.
            def generate(i, values):
                if i == len(base):
                    if 2 not in values and 1 in values:
                        yield sum(b << j for j, b in enumerate(values))
                    return
                for _ in range(3):
                    yield from generate(i+1, values)
                    values = [(x+y) % 3 for x, y in zip(values, base[i])]

            support = [sum(b << j for j, b in enumerate(c)) for c in columns if any(c)]
            for one in generate(0, [0]*len(pm)):
                counts["binary"] += 1
                if any(one & a in (0, a) for a in support):
                    continue
                counts["no_single"] += 1
                counts["nonbip_no_single"] += int(not bipartite(g))
                # A strictly stronger check than the eight-vertex bound
                # at these sizes. Two edges must occur together.
                if not any(a & b and (a & b & one) in (0, a & b)
                           for i, a in enumerate(support) for b in support[:i]):
                    raise AssertionError((e, pm, one))
        print(n, "vertices", dict(counts), flush=True)


def signed(triangle, lengths):
    """Odd subdivisions, return the branch count and an edge list."""
    old = 8 if triangle else 6
    edges = []
    for i, j in product(range(3), repeat=2):
        a = (j if not i else i+2) if triangle else i
        b = j+(5 if triangle else 3)
        edges.append((a, b, int((j-i) % 3 == 1)))
    if triangle:
        edges.extend([((k+1) % 3, (k+2) % 3, 0) for k in range(3)])
    n = old
    out = []
    for i, (u, v, w) in enumerate(edges):
        for _ in range(lengths.get(i, 0)):
            out.extend(((u, n, 0), (n, n+1, 0)))
            u, n = n+1, n+2
        out.append((u, v, w))
    return n, out


def replay():
    from bvn3 import mod3, avoiding
    for t in (False, True):
        n, E = signed(t, {k: 1 for k in range(12 if t else 9)})
        pm = list(matchings(n, [e[:2] for e in E]))
        assert len(pm) == 6
        assert set(mod3(n, E)) == {0, 1}
        for h in (2, 3, 2**101+5):
            weights = [(u, v, h*w+7*(u+v)) for u, v, w in E]
            a = 7*sum(range(n))
            assert avoiding(n, weights, [a, a+h], 3*h) is None
            found = avoiding(n, weights, [a, a+2*h], 3*h)
            assert sum(weights[i][2] for i in found) % (3*h) == (a+h) % (3*h)
        print("Signed example", n, "vertices, six matchings, three quotient tests passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    sweep()
    replay()
