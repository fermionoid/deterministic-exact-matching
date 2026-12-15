"""Independent enumerations for cut-covers.md.

The references use exhaustive vertex cuts, recursive pairing, assignment
subset tables and a slot-mask search independent of the topology proof.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

from cut_profiles import CutCover, independent, union_rank
from gammoid import Gammoid
from fractional_span import CoverMatcher
from odd_blocks import OddBlocks
from verify_gammoid import Reference


def verify_menu(n, arcs, sources, r):
    model = Gammoid(n, arcs, sources)
    ref = Reference(n, arcs, sources)
    cover = CutCover(model, range(n), r)
    stats = Counter(graphs=1, max_support=cover.width)
    allowed = {}
    for k in range(1, r+1):
        for row in combinations(range(n), k):
            rank = ref.rank[frozenset(row)]
            menu = tuple(cover.menus[v] for v in row)
            assert union_rank(menu) == rank, (arcs, sources, row, menu, rank)
            assert independent(menu) == (rank == k)
            stats["rank_checks"] += 1
            if rank == k:
                allowed[row] = False
        if k == 1 and r > 1:
            assert all(not independent((m, m)) for m in cover.menus.values())
    # Enumerate every product in the cover and every transversal in it.
    for parts in cover.partitions(r):
        stats["hashes"] += 1
        for k in range(1, r+1):
            for box in parts.boxes(k):
                stats["products"] += 1
                stats["max_product"] = max(stats["max_product"],
                                           _product(len(cell) for cell in box))
                for x in product(*box):
                    row = tuple(sorted(x))
                    assert row in allowed, (row, box, sources, arcs, r)
                    allowed[row] = True
                    stats["transversals"] += 1
    assert all(allowed.values()), (arcs, sources, r, allowed)
    stats["independent"] = len(allowed)
    return stats


def _product(values):
    x = 1
    for a in values:
        x *= a
    return x


def cuts(i):
    arcs = [(u,v) for j, (u,v) in enumerate(permutations(range(4), 2))
            if (i//15) >> j & 1]
    s = [j for j in range(4) if (1+i%15) >> j & 1]
    return verify_menu(4, arcs, s, len(s))


def directed(i):
    rng = Random(151181+i)
    n = rng.randrange(5, 11)
    s = rng.sample(range(n), rng.randint(2, n))
    p = rng.choice([.1, .21, .32, .5, .7])
    arcs = [(u, v) for u, v in product(range(n), repeat=2) if rng.random() < p]
    r = rng.randint(2, min(5, len(s)))
    result = verify_menu(n, arcs, s, r)
    result["truncated"] = int(r < len(s))
    return result


def by_pairing(n, edges):
    neighbors = [[] for _ in range(n)]
    for u, v, w in edges:
        neighbors[u].append((v, w))
        neighbors[v].append((u, w))

    @lru_cache(None)
    def recurse(mask):
        if not mask:
            return frozenset([0])
        v = mask.bit_length()-1
        rest = mask ^ (1 << v)
        return frozenset(w+b for u, w in neighbors[v] if rest >> u & 1
                         for b in recurse(rest ^ (1 << u)))
    out = recurse((1 << n)-1)
    recurse.cache_clear()
    return out


def by_assignments(n, edges):
    choices = [[] for _ in range(n)]
    for u, v, w in edges:
        choices[u].append((v, w))
        choices[v].append((u, w))
    states = {(0, 0)}
    for row in choices:
        states = {(mask | (1 << v), b+w) for mask, b in states
                  for v, w in row if not mask >> v & 1}
    return {b for mask, b in states}


def verify_spectrum(n, edges, result, ref):
    assert set(result) == ref, (n, edges, result, ref)
    for value, sol in result.items():
        assert len(set(sol)) == len(sol)
        assert all(type(i) is int and 0 <= i < len(edges) for i in sol)
        assert sorted(v for i in sol for v in edges[i][:2]) == list(range(n))
        assert sum(edges[i][2] for i in sol) == value


def general_graph(n, edges, compress=False):
    exact = by_pairing(n, edges)
    model = CoverMatcher(n, edges, compress=compress)
    out = model.spectrum()
    verify_spectrum(n, edges, out, exact)
    stats = Counter(graphs=1, feasible=int(bool(exact)), witnesses=len(out))
    if exact:
        all_totals = by_assignments(n, edges)
        assert {x+y for x, y in product(exact, repeat=2)} <= all_totals
        assert model.input_width == max(all_totals)-min(all_totals)
        assert model.input_width >= 2*(max(exact)-min(exact))
        stats["fractional_gap"] = int(model.input_width > 2*(max(exact)-min(exact)))
        stats["max_assignments_support"] = len(all_totals)
        if compress:
            stats["shrunk"] = int(model.width < model.input_width)
    for field, value in model.stats.items():
        stats[field] = value
    return stats


def four(i):
    edges = [(u, v, (-1, 0, 2)[mask-1]) for j, (u, v) in enumerate(combinations(range(4), 2))
             if (mask := (i >> (2*j)) & 3)]
    return general_graph(4, edges)


def six(i):
    edges = [(u, v, i >> j & 1) for j, (u, v) in enumerate(combinations(range(6), 2))]
    return general_graph(6, edges)


def random_graph(i):
    rng = Random(152931+i)
    n = rng.choice([4, 6, 8, 10])
    potentials = [rng.randint(-500, 500) for _ in range(n)]
    edges = []
    for u, v in combinations(range(n), 2):
        if rng.random() < .37 or v == u+1 and u % 2 == 0 and i % 4:
            for _ in range(1+int(rng.random()<.18)):
                edges.append((u, v, potentials[u]+potentials[v]+rng.randrange(-4, 5)))
    rng.shuffle(edges)
    return general_graph(n, edges)


def wide(i):
    rng = Random(184951+i)
    n = 4 if i % 3 else 6
    scale = 10**(40+i%25)
    potentials = [rng.randrange(-scale, scale) for _ in range(n)]
    edges = [(u,v,potentials[u]+potentials[v]+rng.randrange(2)*scale)
             for u, v in combinations(range(n), 2) if rng.random() < .68]
    return general_graph(n, edges, True)


def cycle_blocks(lengths, surplus, prices, attachments):
    """Odd cycles plus singletons with a list of crossing endpoints per outside vertex."""
    blocks, edges, first = [], [], 0
    for k, price in zip(lengths, prices):
        part = tuple(range(first, first+k))
        first += k
        if k > 1:
            edges += [(u,v,0) for u,v in zip(part, part[1:]+part[:1])]
        blocks.append(part)
    color = [w for k,w in zip(lengths, prices) for _ in range(k)]
    assert len(attachments) == len(lengths)+surplus
    for i, row in enumerate(attachments):
        edges += [(v,first+i,color[v]) for v in row]
    return first+len(attachments), edges, blocks


def check_blocks(n, edges, blocks):
    model = OddBlocks(n, edges, blocks)
    result = model.spectrum()
    ref = by_pairing(n, edges)
    verify_spectrum(n, edges, result, ref)
    stats = Counter(graphs=1, feasible=int(bool(ref)), witnesses=len(ref),
                    max_support=len(ref))
    for key in ('local_tests', 'partitions', 'patterns', 'lift_attempts',
                'changed_port', 'coupled'):
        stats[key] = model.stats[key]
    return stats


def pentagon(i):
    attach = [[j for j in range(5) if i >> (5*x+j) & 1] for x in range(3)]
    return check_blocks(*cycle_blocks((5,), 2, (1,), attach))


def odd_random(i):
    rng = Random(194316+i)
    size = rng.randint(1, 3)
    lengths = [rng.choice([1,3,3,5]) for _ in range(size)]
    surplus = rng.choice([0,2,2,4])
    prices = [rng.randrange(-8, 9)*(10**24 if i % 7 == 0 else 1) for _ in lengths]
    p = rng.choice([.1, .21, .34, .59, .80])
    attach = [[v for v in range(sum(lengths)) if rng.random()<p]
              for x in range(size+surplus)]
    n, edges, blocks = cycle_blocks(lengths, surplus, prices, attach)
    for block in blocks:
        for u, v in combinations(block, 2):
            if rng.random() < .18:
                edges.append((u, v, 0))
    shift = [rng.randint(-39,39) for _ in range(n)]
    edges = [(u,v,w+shift[u]+shift[v]) for u,v,w in edges]
    rng.shuffle(edges)
    return check_blocks(n, edges, blocks)


def triangles(i):
    k = i+1
    m = 4*k
    n, edges, blocks = cycle_blocks([3]*m, 2, [1]*(m//2)+[0]*(m//2),
                                    [range(m*3)]*(m+2))
    model = OddBlocks(n, edges, blocks)
    out = model.spectrum()
    verify_spectrum(n, edges, out, {m//2, m//2+2})
    width = CoverMatcher(n, edges).input_width
    assert width == 2*(m+2)
    return Counter(graphs=1, witnesses=2, max_order=n,
                   max_width=width, max_surplus=model.surplus)


def hall_lower(ordinary, expanded, groups):
    """All-omissions condition, directly on subsets of the destination colors."""
    unions = [(0,0)]
    for a, b in zip(ordinary, expanded):
        unions.extend([(u|a,v|b) for u,v in unions])
    for y, (u,v) in enumerate(unions):
        allowed = sum(max((g & u).bit_count(), int(bool(g & v))) for g in groups)
        if allowed < y.bit_count():
            return False
    return True


def by_choices(ordinary, expanded, groups):
    """Independent reference on masks of occupied slots and spent group allowances."""
    owner = {j:1 << i for i,g in enumerate(groups)
             for j in range(len(ordinary)) if g >> j & 1}
    states = {(0,0)}
    for a,b in zip(ordinary, expanded):
        more = set()
        for used, spent in states:
            rest = b & ~used
            while rest:
                slot = rest & -rest
                rest -= slot
                bit = owner[slot.bit_length()-1]
                if a & slot:
                    more.add((used|slot, spent))
                elif not (bit & spent):
                    more.add((used|slot, spent|bit))
        states = more
        if not states:
            return False
    return True


@lru_cache(maxsize=1)
def _rows4():
    return tuple((a,b) for a in range(16) for b in range(16) if a & ~b == 0)


def _multisets(n, k, start, stop):
    """Sorted k-tuples from 0..n-1, generated directly in the requested range."""
    from math import comb
    if not 0 <= start <= stop <= comb(n+k-1, k):
        raise ValueError("multiset range")
    def visit(v, remaining, prefix, base):
        if remaining == 0:
            yield prefix
            return
        for a in range(v, n):
            size = comb(n-a+remaining-2, remaining-1)
            if base >= stop:
                return
            if base+size > start:
                yield from visit(a, remaining-1, prefix+(a,), base)
            base += size
    yield from visit(0, k, (), 0)


def hall_four(start, stop):
    pairs = _rows4()
    groups = (3,12)
    stats = Counter()
    for positions in _multisets(len(pairs), 4, start, stop):
        a, b = zip(*(pairs[j] for j in positions))
        stats["graphs"] += 1
        if hall_lower(a,b,groups):
            assert by_choices(a,b,groups)
            stats["passes"] += 1
            stats["needs_changes"] += int(not by_choices(a,a,groups))
    return stats


def hall_random(i):
    rng = Random(231747+i)
    m = rng.randint(2,4)
    sizes = [rng.randint(2,3) for _ in range(m)]
    n = sum(sizes)
    groups = tuple(((1<<q)-1) << sum(sizes[:j]) for j,q in enumerate(sizes))
    p = rng.choice([.12,.25,.36])
    a, b = [], []
    for _ in range(n):
        x = sum(1<<j for j in range(n) if rng.random()<p)
        y = x | sum(1<<j for j in range(n) if rng.random()<.19)
        a.append(x)
        b.append(y)
    valid = hall_lower(a,b,groups)
    if valid:
        assert by_choices(a,b,groups)
    return Counter(graphs=1, passes=int(valid),
                   needs_changes=int(valid and not by_choices(a,a,groups)))


CHECKS = {"cuts":(cuts, 61440), "directed":(directed, 1200),
          "four":(four, 4096), "six":(six, 32768), "random":(random_graph, 1200),
          "wide":(wide, 120), "pentagon":(pentagon, 32768), "odd":(odd_random, 1200),
          "triangles":(triangles, 6), "hall":(None, 1929501), "hall_random":(hall_random, 6000)}


def run(family, start, stop):
    check, size = CHECKS[family]
    if not 0 <= start <= stop <= size:
        raise ValueError("bad verification range")
    if family == "hall":
        return hall_four(start, stop)
    stats = Counter()
    for i in range(start, stop):
        for key, value in check(i).items():
            if key.startswith("max_"):
                stats[key] = max(stats[key], value)
            else:
                stats[key] += value
    return stats


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--family", choices=tuple(CHECKS))
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int)
    args = parser.parse_args()
    if args.family is None:
        if args.start or args.stop is not None:
            parser.error("select a family for a range")
        for name in CHECKS:
            print(name, dict(run(name, 0, 1 if name == "triangles" else 8)))
    else:
        end = CHECKS[args.family][1] if args.stop is None else args.stop
        print(args.family, dict(run(args.family, args.start, end)))
