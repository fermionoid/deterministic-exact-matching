"""Find two chord groups with few disjoint pivots (wheel_parity.md, §1.2)."""


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _solve(block_a, block_b, force_a, force_b):
    """Solve the two sets of forbidden monochromatic pairs by implication."""
    n = len(block_a)
    # Bit i means i in A, bit n+i means i in B. Each symmetric block list
    # supplies both an implication and its contrapositive.
    arcs = [neighbors << n for neighbors in block_a] + list(block_b)

    def extend(state, todo):
        while todo:
            bit = todo & -todo
            todo ^= bit
            state |= bit
            if state & (state >> n):
                return None
            todo |= arcs[bit.bit_length() - 1] & ~state
        return state

    state = extend(0, force_a | (force_b << n))
    if state is None:
        return None
    for i in range(n):
        if ((state >> i) | (state >> (i + n))) & 1:
            continue
        # Any consistent closed set of literals can be imposed on a
        # satisfying assignment. Overriding it cannot violate an implication:
        # both that implication and its contrapositive are closed.
        trial = extend(state, 1 << i)
        if trial is None:
            trial = extend(state, 1 << (n + i))
            if trial is None:
                return None
        state = trial
    return state & ((1 << n) - 1)


def _children(rows, alive, blocked, forced):
    """Guess the next greedy pivot and forbid every earlier candidate."""
    clauses = list(blocked)
    for i in _bits(alive):
        bit_i = 1 << i
        candidates = rows[i] & alive & ~bit_i & ~clauses[i]
        for j in _bits(candidates):
            bit_j = 1 << j
            if not ((clauses[i] | clauses[j]) & forced):
                remaining = alive ^ bit_i ^ bit_j
                updated = list(rows)
                for u in _bits(remaining):
                    if rows[u] & bit_j:
                        updated[u] ^= rows[i]
                yield tuple(updated), remaining, tuple(clauses), forced | bit_i | bit_j
            if forced & bit_i and forced & bit_j:
                return
            clauses[i] |= bit_j
            clauses[j] |= bit_i


def _guesses(cross, budget, forced, excluded):
    """Yield feasible single-side prefixes, stopping at each possible length."""
    n = len(cross)
    initial = (cross, ((1 << n) - 1) ^ excluded, (0,) * n, forced)
    # A stack of iterators avoids recursion and keeps just one path of pivots.
    stack = [iter((initial,))]
    while stack:
        item = next(stack[-1], None)
        if item is None:
            stack.pop()
            continue
        rows, alive, blocked, required = item
        used = len(stack) - 1
        if used < budget:
            stack.append(_children(rows, alive, blocked, required))

        # A Schur complement with different row and column pivots need
        # not be symmetric. Check both directions and symmetrize clauses.
        final = list(blocked)
        for i in _bits(alive):
            bit = 1 << i
            conflicts = rows[i] & alive & ~bit
            final[i] |= conflicts
            for j in _bits(conflicts):
                final[j] |= bit
        opposite = 0
        for i in _bits(required):
            opposite |= final[i]
        if not opposite & required:
            yield used, final, required, opposite


def partition(cross, k):
    """Return an A-mask, or None if no grouping has <=k greedy pivots in total.

    cross is a symmetric zero-diagonal binary matrix, with rows encoded as
    nonnegative integers. Bit j of row i is C[i,j]. Omit the wrap coordinate.
    Call chord_rank._completion separately on each group in original index
    order. The sum of their completed ranks is at most 3*k. A grouping is
    always found if some two groups have optimal diagonal ranks summing to
    at most k. A returned mask of zero is valid.

    Enumerating ordered disjoint pivots takes (n+2)**(2*k+O(1)) bit time.
    Earlier-entry clauses force precisely the pivot order of _completion,
    since restricting to a group commutes with elimination at its pivots.
    """
    if not isinstance(k, int) or k < 0:
        raise ValueError("expected a nonnegative pivot budget")
    cross = tuple(cross)
    n = len(cross)
    if any(not isinstance(row, int) or row < 0 or row >> n or row & (1 << i)
           for i, row in enumerate(cross)):
        raise ValueError("expected zero-diagonal n-bit rows")
    for i, row in enumerate(cross):
        if any(not (cross[j] & (1 << i)) for j in _bits(row)):
            raise ValueError("expected a symmetric matrix")
    if k >= n // 2:
        return (1 << n) - 1

    # The two sides are interchangeable. Fix the first chord on side A.
    for used, block_a, force_a, force_b in _guesses(cross, k, 1, 0):
        for _, block_b, need_b, need_a in _guesses(cross, k - used, force_b, force_a):
            mask = _solve(block_a, block_b, force_a | need_a, need_b)
            if mask is not None:
                return mask
    return None


def _self_test():
    """Exhaust small symmetric matrices, including ones not from chord diagrams."""
    from functools import lru_cache
    from itertools import combinations
    from random import Random
    if __package__:
        from .chord_rank import _completion
    else:
        from chord_rank import _completion

    @lru_cache(None)
    def costs(rows):
        def rank(diagonal):
            work = [row ^ (diagonal & (1 << i)) for i, row in enumerate(rows)]
            pivots = 0
            for j in range(len(rows)):
                pos = next((i for i in range(pivots, len(rows)) if work[i] >> j & 1), None)
                if pos is None:
                    continue
                work[pivots], work[pos] = work[pos], work[pivots]
                for i in range(pivots + 1, len(rows)):
                    if work[i] >> j & 1:
                        work[i] ^= work[pivots]
                pivots += 1
            return pivots

        # Replay each first nonzero off-diagonal pivot in a dense matrix.
        dense = [[row >> j & 1 for j in range(len(rows))] for row in rows]
        count = 0
        while True:
            first = next(((i, j) for i, row in enumerate(dense)
                          for j, x in enumerate(row) if i != j and x), None)
            if first is None:
                break
            a, b = first
            rest = [i for i in range(len(dense)) if i not in first]
            dense = [[dense[i][j] ^ (dense[i][b] & dense[a][j]) for j in rest]
                     for i in rest]
            count += 1
        best = min(rank(d) for d in range(1 << len(rows)))
        actual = rank(_completion(rows))
        assert count <= best <= actual <= 3 * count
        return count, best, actual

    def group(rows, mask):
        ids = list(_bits(mask))
        return tuple(sum(((rows[i] >> j) & 1) << t for t, j in enumerate(ids))
                     for i in ids)

    def verify(rows):
        n = len(rows)
        full = (1 << n) - 1

        def score(mask):
            a = costs(group(rows, mask))
            b = costs(group(rows, full ^ mask))
            return tuple(x + y for x, y in zip(a, b))

        table = [score(mask) for mask in range(1 << n)]
        greedy = min(t[0] for t in table)
        optimal = min(t[1] for t in table)
        for k in range(n // 2 + 1):
            result = partition(rows, k)
            assert (result is None) == (greedy > k), (rows, k, result, greedy)
            if result is None:
                assert optimal > k
            else:
                assert 0 <= result <= full
                used, _, actual = table[result]
                assert used <= k and actual <= 3 * k, (rows, k, result, actual)
        return n // 2 + 1

    rng = Random(2912)
    count = trials = 0
    for n in range(9):
        pairs = list(combinations(range(n), 2))
        masks = (range(1 << len(pairs)) if n <= 5 else
                 [rng.getrandbits(len(pairs)) for _ in range(12)])
        for mask in masks:
            rows = [0] * n
            for i in _bits(mask):
                u, v = pairs[i]
                rows[u] |= 1 << v
                rows[v] |= 1 << u
            trials += verify(rows)
            count += 1
    print("All checks passed:", count, "matrices,", trials, "budgets")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    _self_test()
