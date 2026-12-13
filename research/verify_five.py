"""Finite step in the classification in five.md. Python 3.10+, standard library.

Enumerate all simple braces formed by adding one thin edge after splitting
zero, one or two vertices of a labeled member of the list.  Do not quotient
by symmetries in the search.  Check the surviving perfect matching functions
by actual row/column permutations, optional transpose and optional 2-f.
"""
from collections import Counter
from itertools import permutations, product


def standard(n):
    if n == 3:
        return {(i, j): 2*int(i == j) for i, j in product(range(3), repeat=2)}
    if n == 4:
        w = {(0, 1): 3, (0, 2): 2, (0, 3): 4, (1, 0): 3, (1, 2): 2, (2, 0): 4}
        return {(i, j): w.get((i, j), 0) for i, j in product(range(4), repeat=2)
                if i != j or i == 0}
    if n == 5:
        return {(i, (i+a) % n): (2*(i == 0)-(a == 1)) % 5
                for i, a in product(range(n), (-1, 0, 1))}
    raise ValueError("outside the list")


def matchings(n, w):
    adj = [[] for _ in range(n)]
    for i, j in w:
        adj[i].append(j)

    def gen(i, used, partial):
        if i == n:
            yield partial
            return
        for j in adj[i]:
            if used >> j & 1:
                continue
            yield from gen(i+1, used | (1 << j), partial+((i, j),))
    return gen(0, 0, ())


def function(n, w):
    return {p: sum(w[e] for e in p) % 5 for p in matchings(n, w)}


def brace(n, w):
    rows, cols = [0]*n, [0]*n
    for i, j in w:
        rows[i] |= 1 << j
        cols[j] |= 1 << i
    if any(s.bit_count() < 3 for s in rows+cols):
        return False
    for x in range(1, (1 << n)-1):
        if x.bit_count() > n-2:
            continue
        neighbors = 0
        for k in range(n):
            if x >> k & 1:
                neighbors |= rows[k]
        if neighbors.bit_count() < x.bit_count()+2:
            return False
    return True


def equivalent(n, w):
    """Compare the whole function, not just the multiset of its values."""
    if n not in (3, 4, 5) or len(w) != len(standard(n)):
        return False
    source, dest = function(n, w), function(n, standard(n))
    if len(source) != len(dest):
        return False
    perms = list(permutations(range(n)))
    for transpose, reflect in product((False, True), repeat=2):
        step = -1 if transpose else 1
        target = {tuple(sorted(e[::step] for e in p)): (2-v if reflect else v)
                  for p, v in dest.items()}
        if Counter(target.values()) != Counter(source.values()):
            continue
        for r, c in product(perms, repeat=2):
            if all(target.get(tuple(sorted((r[i], c[j]) for i, j in p))) == v
                   for p, v in source.items()):
                return True
    return False


def extensions(n, w, row, col, counts):
    """row and col designate contracted vertices to split, or None."""
    size = n+int(row is not None)+int(col is not None)
    r = n if row is not None else None
    c = n+int(row is not None) if col is not None else None
    # New edge joins the two centers, using an existing endpoint if unsplit.
    heads = [r] if r is not None else range(n)
    tails = [c] if c is not None else range(n)
    fixed = {e: w[e] for e in w if e[0] != row and e[1] != col}
    if r is not None:
        fixed[row, r] = fixed[r, r] = 0
    if c is not None:
        fixed[c, col] = fixed[c, c] = 0
    old = function(n, w)

    def variants(edge):
        i, j = edge
        copies = list(product((i, r) if i == row else (i,), (j, c) if j == col else (j,)))
        # Choosing a single different parallel edge must already give legal values.
        allowed = [d for d in range(5) if all((v+d) % 5 <= 2 for p, v in old.items()
                                              if edge in p)]
        for shifts in product([None]+allowed, repeat=len(copies)):
            if 0 in shifts:  # at least one representative with its original label
                yield {e: (w[edge]+d) % 5 for e, d in zip(copies, shifts) if d is not None}

    split = [e for e in w if e[0] == row or e[1] == col]
    for changes in product(*(variants(e) for e in split)):
        graph = fixed.copy()
        for change in changes:
            graph.update(change)
        for edge in product(tails, heads):
            if edge in graph:
                continue
            candidate = graph | {edge: 0}
            if not brace(size, candidate):
                continue
            counts[size, "braces"] += 1
            # For every matching using the new edge, test all possible labels at once.
            shifts = set(range(5))
            for p in matchings(size, candidate):
                s = sum(candidate[h] for h in p) % 5
                if edge in p:
                    shifts.intersection_update({(-s) % 5, (1-s) % 5, (2-s) % 5})
                elif s > 2:
                    shifts.clear()
                if not shifts:
                    break
            for label in sorted(shifts):
                counts[size, "valid"] += 1
                yield size, candidate | {edge: label}


def nonaffine_witness(n, w):
    """Find an explicit relation on three matchings with unequal integer sums."""
    from itertools import combinations
    vals = function(n, w)
    seen = {}
    for triple in combinations(vals, 3):
        key = tuple(sorted(e for p in triple for e in p))
        total = sum(vals[p] for p in triple)
        other, old = seen.setdefault(key, (triple, total))
        if old != total:
            return other, triple
    raise AssertionError("missing certificate")


def verify():
    for n in (3, 4, 5):
        w = standard(n)
        if not brace(n, w) or set(function(n, w).values()) != {0, 1, 2}:
            raise AssertionError(w)
        nonaffine_witness(n, w)
        counts = Counter()
        for row, col in product([None]+list(range(n)), repeat=2):
            for size, candidate in extensions(n, w, row, col, counts):
                if not equivalent(size, candidate):
                    raise AssertionError((n, row, col, candidate))
        for k in range(n, n+3):
            print(f"{n} -> {k}: {counts[k, 'braces']} examined, {counts[k, 'valid']} valid")
        expected = {4: 24, 5: 12} if n == 3 else {}
        if any(counts[k, "valid"] != expected.get(k, 0) for k in range(n, n+3)):
            raise AssertionError(counts)


if __name__ == "__main__":
    verify()
