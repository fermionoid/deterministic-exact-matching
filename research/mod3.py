"""Deterministic perfect matching with a prescribed residue mod 3, bipartite.

Each part has vertices numbered 0..n-1. Each edge is (row, column, label).
Parallel edges and arbitrary integer labels are allowed. The public functions
residues(n, edges) and find_matching(n, edges, target) need only Python 3.10+.

Internal edge dictionaries store sets of labels as three-bit masks.
See mod3.md for the proof and the distinction from exact red counts.
"""
from itertools import permutations

FULL = 7
VALUES = tuple(tuple(i for i in range(3) if mask >> i & 1) for mask in range(8))
ADD = tuple(tuple(sum(1 << t for t in {(a+b) % 3 for a in u for b in v})
                  for v in VALUES) for u in VALUES)


def _input(n, edges):
    if n < 0:
        raise ValueError("negative part size")
    g = {}
    for u, v, w in edges:
        if not (0 <= u < n and 0 <= v < n):
            raise ValueError("endpoint outside the bipartition")
        g[u, v] = g.get((u, v), 0) | (1 << (w % 3))
    return g


def _matching(n, g):
    """Bipartite augmenting paths, returning the column assigned to each row."""
    adj = [[] for _ in range(n)]
    for i, j in g:
        adj[i].append(j)
    left = [-1]*n
    right = [-1]*n
    for r in range(n):
        reached = [-1]*n
        queue = [r]
        last = -1
        for i in queue:
            for j in adj[i]:
                if reached[j] != -1:
                    continue
                reached[j] = i
                if right[j] == -1:
                    last = j
                    break
                queue.append(right[j])
            if last != -1:
                break
        if last == -1:
            return None
        while last != -1:
            i = reached[last]
            left[i], right[last], last = last, i, left[i]
    return left


def _directed(n, g, p):
    """Contract a reference matching. Vertex i is matched to p[i]."""
    inv = [0]*n
    for i, j in enumerate(p):
        inv[j] = i
    out = [set() for _ in range(n)]
    for i, j in g:
        out[i].add(inv[j])
    return out


def _components(out):
    """Strong components via bitset transitive closure."""
    n = len(out)
    active = range(n)
    reach = [0]*n
    for i in active:
        reach[i] = sum(1 << j for j in out[i] | {i})
    for i in active:
        bit = 1 << i
        for j in active:
            if reach[j] & bit:
                reach[j] |= reach[i]
    groups = {}
    for i in active:
        groups.setdefault(reach[i], []).append(i)
    # Equal reach sets are equivalent to mutual reachability.
    return list(groups.values())


def _induce(g, rows, cols):
    rmap = {u: i for i, u in enumerate(rows)}
    cmap = {v: j for j, v in enumerate(cols)}
    return {(rmap[u], cmap[v]): mask for (u, v), mask in g.items()
            if u in rmap and v in cmap}


def _potentials(n, g, excluded):
    """Fit mod-3 vertex potentials after deleting the specified vertices.

    Rows have numbers 0..n-1, columns n..2*n-1. The excluded potentials
    are set to zero. A multi-label edge forbids a fit unless it is deleted.
    """
    graph = [[] for _ in range(2*n)]
    for (i, j), mask in g.items():
        u, v = i, n+j
        if u in excluded or v in excluded:
            continue
        if mask.bit_count() != 1:
            return None
        w = VALUES[mask][0]
        graph[u].append((v, w))
        graph[v].append((u, w))
    potential = [None]*(2*n)
    for root in range(2*n):
        if potential[root] is not None:
            continue
        potential[root] = 0
        queue = [root]
        for u in queue:
            for v, w in graph[u]:
                val = (w-potential[u]) % 3
                if potential[v] is None:
                    potential[v] = val
                    queue.append(v)
                elif potential[v] != val:
                    return None
    return potential


def _tiny(n, g):
    table = {j: 0 for i, j in g if i == 0}
    for p in permutations(range(n)):
        t = 1
        for i in range(1, n):
            t = ADD[t][g.get((i, p[i]), 0)]
        if p[0] in table:
            table[p[0]] |= t
    return table


def _leaf(n, g):
    """On a brace, fit potentials off the marker and one more vertex."""
    if n <= 3:
        return _tiny(n, g)
    for center in range(2*n):
        pot = _potentials(n, g, {0, center})
        if pot is None:
            continue
        total = sum(pot)
        table = {}
        for i, j in g:
            if i != 0:
                continue
            base = 1 << ((total-pot[0]-pot[n+j]) % 3)
            if center in (0, n+j):
                table[j] = base
                continue
            # Every pair of disjoint edges of a brace extends to a matching.
            labels = 0
            for (a, b), mask in g.items():
                if a != 0 and b != j and center in (a, n+b):
                    shift = 1 << ((-pot[a]-pot[n+b]) % 3)
                    labels |= ADD[mask][shift]
            assert labels
            table[j] = ADD[base][labels]
        return table
    # If every residual set had at most two values, independently shifting
    # the marker labels to avoid residue 2 would give a star certificate.
    return None


def _reach(adj, root, skip):
    seen = {root}
    queue = [root]
    for u in queue:
        for v in adj[u]:
            if v != skip and v not in seen:
                seen.add(v)
                queue.append(v)
    return seen


def _split(n, g):
    """Return a nontrivial |N(X)| = |X| + 1 cut or None if this is a brace."""
    p = _matching(n, g)
    assert p is not None
    out = _directed(n, g, p)
    back = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            back[v].add(u)
    for skip in range(n):
        root = int(skip == 0)
        x = _reach(out, root, skip)
        if len(x) == n-1:
            y = _reach(back, root, skip)
            if len(y) == n-1:
                continue
            x = set(range(n)) - y - {skip}
        t = {j for i, j in g if i in x}
        assert len(t) == len(x)+1
        return x, t
    return None


def _ports(n, g):
    """On a connected matching-covered support, disregard the first row labels.

    Return all possible *residual* sums conditioned on its chosen column.
    None certifies that some column has the full set of three residuals.
    """
    cut = _split(n, g) if n > 3 else None
    if cut is None:
        return _leaf(n, g)
    x, t = cut
    other_rows = set(range(n)) - x
    other_cols = set(range(n)) - t
    cross = [(i, j, mask) for (i, j), mask in g.items() if i in other_rows and j in t]
    if 0 not in x:
        # Compute the side X union T first. The artificial row has label zero.
        cols = sorted(t)
        index = {v: j for j, v in enumerate(cols)}
        small = _induce(g, [-1, *sorted(x)], cols)
        for _, v, _ in cross:
            small[0, index[v]] = 1
        tab = _ports(len(t), small)
        if tab is None:
            return None
        rows = sorted(other_rows)
        idx = {u: i for i, u in enumerate(rows)}
        keep = sorted(other_cols)
        new = len(keep)
        main = _induce(g, rows, keep)
        for u, v, mask in cross:
            e = idx[u], new
            main[e] = main.get(e, 0) | ADD[mask][tab[index[v]]]
        ans = _ports(len(rows), main)
        if ans is None:
            return None
        # A marked edge crossing the cut had its full label, including the
        # interior contribution, disregarded in main. Restore that contribution.
        return {v: (ADD[ans[new]][tab[index[v]]] if v in t else ans[keep.index(v)])
                for u, v in g if u == 0}
    # The far side has one extra row. Transpose so the artificial marker is a row.
    cols = sorted(other_rows)
    index = {u: j for j, u in enumerate(cols)}
    piece = _induce(g, cols, [-1, *sorted(other_cols)])
    small = {(j, i): mask for (i, j), mask in piece.items()}
    for u, _, _ in cross:
        small[0, index[u]] = 1
    tab = _ports(len(cols), small)
    if tab is None:
        return None
    keep = sorted(t)
    idx = {v: j for j, v in enumerate(keep)}
    main = _induce(g, sorted(x), keep)
    for u, v, mask in cross:
        e = len(x), idx[v]
        main[e] = main.get(e, 0) | ADD[mask][tab[index[u]]]
    ans = _ports(len(t), main)
    if ans is None:
        return None
    return {keep[j]: val for j, val in ans.items()}


def _residue_mask(n, g):
    p = _matching(n, g)
    if p is None:
        return 0
    out = _directed(n, g, p)
    answer = 1
    for group in _components(out):
        piece = _induce(g, group, [p[i] for i in group])
        table = _ports(len(group), piece)
        if table is None:
            return FULL
        part = 0
        for j, labels in table.items():
            part |= ADD[piece[0, j]][labels]
        answer = ADD[answer][part]
        if answer == FULL:
            return FULL
    return answer


def residues(n, edges):
    """Attainable sums modulo three. The empty graph has the empty matching."""
    return set(VALUES[_residue_mask(n, _input(n, edges))])


def find_matching(n, edges, target):
    """Return the original edges of a matching, or None if no such matching exists."""
    edges = list(edges)
    g = _input(n, edges)
    target %= 3
    if not (_residue_mask(n, g) >> target & 1):
        return None
    chosen = []
    remaining = list(range(n))
    for u in range(n):
        for a, b, w in edges:
            if a != u or b not in remaining:
                continue
            cols = [v for v in remaining if v != b]
            rest = _induce(g, range(u+1, n), cols)
            next_target = (target-w) % 3
            if _residue_mask(n-u-1, rest) >> next_target & 1:
                chosen.append((u, b, w))
                remaining = cols
                target = next_target
                break
        else:
            raise AssertionError("self-reduction failed to extend the prefix")
    assert target == 0
    return chosen


if __name__ == "__main__":
    example = [(i, j, int(i != j)) for i in range(5) for j in range(5)]
    print("Attainable residues:", sorted(residues(5, example)))
    print("A witness for residue 1:", find_matching(5, example, 1))
