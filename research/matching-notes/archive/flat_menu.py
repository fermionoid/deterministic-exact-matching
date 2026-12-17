"""Safe Cartesian products for the flat tests in §98.5 and flat_boxes.md.

Each vertex carries its short records and, attached to each record, the
short records of its ordinary checkpoints.  A modulus groups vertices by
this entire colored profile.  There are d^O(d) tokens per profile.  Thus
the number of profiles (and of products for a bounded number of variables)
is a parameter-dependent power of log(input size).
"""
from functools import lru_cache
from itertools import product

if __package__:
    from .exposure_network import rank
    from .exposure_paths import traces
else:
    from exposure_network import rank
    from exposure_paths import traces


def _disjoint(palettes):
    """Choose one mask per position. Masks in distinct positions cannot meet."""
    states = {0}
    for palette in sorted(palettes, key=len):
        states = {used | mask for used in states for mask in palette
                  if not used & mask}
        if not states:
            return False
    return True


def _accept(rows, checks, pairs, boundary):
    # Each row contains (primary mask, attached checkpoint palettes) pairs.
    options = {i: frozenset(mask for mask, _ in row) for i, row in rows.items()}
    if not all(_disjoint([options[i] for i in col]) for col in checks):
        return False
    for x, y in pairs:
        # Checkpoints use fresh records for the original endpoints. Only the
        # checkpoint *itself* is bound to the particular primary record.
        @lru_cache(None)
        def covered(point):
            return any(_disjoint([options[i] for i in col] + [point])
                       for col in (x, y))

        if not all(map(covered, boundary)):
            return False
        for col in (x, y):
            allowed = [frozenset(mask for mask, attached in rows[i]
                                 if all(map(covered, attached))) for i in col]
            if not _disjoint(allowed):
                return False
    return True


def _colored(records, numbers, modulus, watched, boundary, domains, keys):
    def mask(record):
        bits = 0
        for u in record:
            bits |= 1 << (numbers[u] % modulus)
        return bits

    @lru_cache(None)
    def options(v):
        return frozenset(map(mask, records[v]))

    @lru_cache(None)
    def profile(v):
        return frozenset((mask(t), frozenset(options(u) for u in t & watched))
                         for t in records[v])

    fixed = {i: profile(~i) for i in keys if i < 0}
    groups = []
    for i, domain in enumerate(domains):
        parts = {}
        for v in sorted(domain):
            key = profile(v) if i in keys else ()
            parts.setdefault(key, set()).add(v)
        groups.append({key: frozenset(vals) for key, vals in parts.items()})
    return fixed, groups, frozenset(map(options, boundary))


def _singletons(sources, rules, domains, checks, pairs, watched):
    @lru_cache(None)
    def independent(points):
        return rank(sources, rules, points) == len(points)

    for choice in product(*map(sorted, domains)):
        def resolve(col):
            return tuple(choice[i] if i >= 0 else ~i for i in col)

        if all(independent(resolve(x)) for x in checks) and all(
                independent(resolve(x) + (v,)) or independent(resolve(y) + (v,))
                for x, y in pairs for v in watched):
            yield tuple(frozenset([v]) for v in choice)


def menus(sources, rules, ordinary, domains, checks, bad, alternatives, *, force=False):
    """Yield tuples of frozensets whose union of products is the feasible set.

    Network format: nonnegative vertex IDs, rules[v] lists predecessors of
    each nonsource v. Each column in checks must be independent. Its entries
    are variable indices i >= 0 or fixed actual vertices encoded as ~v.
    For each (X,Y) in alternatives, both columns must be independent and
    every o in bad & ordinary must extend at least one of them independently.
    Repeated occurrences of a point in one column are always dependent.

    For nonvacuous universal tests, bad must be a flat and no ordinary vertex
    may lie in the closure of the other side. force=True disables the
    small-instance shortcut. All domains are allowed to overlap.
    """
    sources = frozenset(sources)
    rules = {v: frozenset(pred) for v, pred in rules.items() if v not in sources}
    vertices = sources.union(rules)
    ordinary, bad = frozenset(ordinary), frozenset(bad)
    domains = tuple(map(frozenset, domains))
    pairs = tuple(dict.fromkeys((tuple(x), tuple(y)) for x, y in alternatives))
    checks = tuple(dict.fromkeys([tuple(x) for x in checks] +
                                 [x for pair in pairs for x in pair]))
    keys = {i for x in checks for i in x}
    if (any(v < 0 for v in vertices) or not ordinary | bad <= vertices
            or any(not pool <= vertices for pool in (*rules.values(), *domains))
            or any(i >= len(domains) or (i < 0 and ~i not in vertices) for i in keys)):
        raise ValueError("invalid network, domain or column index")
    d = len(sources)
    if not all(domains) or any(len(x) > d or len(set(x)) < len(x) for x in checks):
        return
    watched = ordinary & bad if pairs else frozenset()
    if not watched:
        pairs = ()
    else:
        rest = vertices - ordinary
        for base in (bad, rest):
            r = rank(sources, rules, base)
            if any(rank(sources, rules, base | {v}) == r for v in vertices - base):
                raise ValueError("bad and the nonordinary side must be flats")
    if not keys:
        yield domains
        return
    small = max(8, d + 3)
    if not force and len(ordinary) <= small and all(len(pool) <= small for pool in domains):
        yield from _singletons(sources, rules, domains, checks, pairs, watched)
        return

    boundary = {v for v in watched if v in sources or not rules[v] <= bad}
    records = traces(sources, rules, vertices)
    numbers = {v: i for i, v in enumerate(sorted(vertices))}
    # A fixed feasible tuple needs at most d^2 vertices per primary test.
    # For each pair allow fresh primary records, d boundary checkpoints,
    # and one extra disjoint linkage per checkpoint on either primary row.
    budget = (len(checks) * d**2 +
              len(pairs) * (2 * d**2 + (2 * d**2 + d) * d**2))
    n = len(vertices)
    limit = min(n, 8 * (budget + 1)**2 * n.bit_length() + 4)
    seen = set()
    for modulus in range(max(map(len, checks)), limit + 1):
        fixed, groups, anchors = _colored(records, numbers, modulus, watched,
                                           boundary, domains, keys)
        for profiles in product(*groups):
            box = tuple(parts[p] for parts, p in zip(groups, profiles))
            if box in seen:
                continue
            rows = dict(fixed)
            rows.update(enumerate(profiles))
            if _accept(rows, checks, pairs, anchors):
                seen.add(box)
                yield box
