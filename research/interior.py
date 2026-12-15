"""Dense two-color boards where all terms at several degrees pair off.

Given d+1 balanced permutation pairs for the proposed weights, build a
complete board with a consecutive set of attainable counts. The routine
does not search for those pairs. See interior.md for the hypotheses.
"""
from dataclasses import dataclass
from math import prod

from birkhoff import one_cycle


@dataclass(frozen=True)
class Core:
    rows: tuple
    columns: tuple
    first: tuple
    second: tuple

    def validate(self, k):
        if len(self.rows) != k or len(self.columns) != k:
            raise ValueError("core dimensions do not match")
        for p in (self.first, self.second):
            if len(p) != k or set(p) != set(range(k)):
                raise ValueError("a local assignment is not a permutation")
        c = one_cycle(self.first, self.second)
        if not c or len(c) % 2:
            raise ValueError("the exchange must be exactly one even cycle")

    def images(self, local):
        return tuple(self.columns[j] for j in local)

    def products(self, factor):
        return tuple(prod(factor(i, j) for i, j in zip(self.rows, self.images(p)))
                     for p in (self.first, self.second))

    def exponents(self, score):
        return tuple(sum(score(i, j) for i, j in zip(self.rows, self.images(p)))
                     for p in (self.first, self.second))


@dataclass(frozen=True)
class Board:
    matrix: tuple
    cores: tuple
    majority: str
    q: int
    s: int
    t: int

    @property
    def d(self):
        return len(self.cores)-1

    def count(self, perm):
        return sum(self.matrix[i][j] != self.majority for i, j in enumerate(perm))

    def partner(self, perm):
        """Flip the lowest indexed intact core. Counts refer to the minority."""
        n = len(self.matrix)
        if len(perm) != n or set(perm) != set(range(n)):
            raise ValueError("expected a permutation of the full board")
        if self.count(perm) > self.q+self.d:
            raise ValueError("count is outside the protected interval")
        for core in self.cores:
            selected = tuple(perm[i] for i in core.rows)
            a, b = core.images(core.first), core.images(core.second)
            if selected == a or selected == b:
                out = list(perm)
                for i, j in zip(core.rows, b if selected == a else a):
                    out[i] = j
                return tuple(out)
        raise AssertionError("no intact core")


def build(n, red_target, s, cores):
    """The first unassigned indices are the head. The rest form the tail."""
    cores = tuple(cores)
    d = len(cores)-1
    if n <= 0 or not 1 <= d <= min(red_target, n-red_target) or s < 1:
        raise ValueError("bad size, target, head size or number of cores")
    k = len(cores[0].rows)
    h = (d+1)*k
    q = min(red_target, n-red_target)-d
    t = n-2*s-q-h
    if h < s or not 0 <= t < h:
        raise ValueError("need h >= s and 0 <= t < h")
    all_rows, all_cols = set(), set()
    for c in cores:
        c.validate(k)
        all_rows.update(c.rows)
        all_cols.update(c.columns)
    universe = set(range(n))
    if (len(all_rows) != h or len(all_cols) != h or
            not all_rows <= universe or not all_cols <= universe):
        raise ValueError("overlapping or out-of-range core indices")
    other_rows = sorted(universe-all_rows)
    other_cols = sorted(universe-all_cols)
    head_rows, tail_rows = other_rows[:s+q], other_rows[s+q:]
    head_cols, tail_cols = other_cols[:s], other_cols[s:]
    major, minor = ("B", "R") if 2*red_target <= n else ("R", "B")
    grid = [[minor]*n for _ in range(n)]
    for rows, columns in ((head_rows, head_cols), (tail_rows, tail_cols),
                          (all_rows, head_cols), (tail_rows[:s-1], all_cols)):
        for i in rows:
            for j in columns:
                grid[i][j] = major
    for c in cores:
        for p in (c.first, c.second):
            for i, j in zip(c.rows, c.images(p)):
                grid[i][j] = major
    return Board(tuple("".join(row) for row in grid), cores, major, q, s, t)


def example(n=12, red_target=1, s=2):
    """Two shifted four-row cores for the exponents i*j and i*j*j."""
    p, q = (0, 2, 1, 3), (1, 0, 3, 2)
    a = Core((0, 1, 3, 4), (0, 1, 2, 3), p, q)
    b = Core((5, 6, 8, 9), (4, 5, 6, 7), p, q)
    return build(n, red_target, s, (a, b))


if __name__ == "__main__":
    print("\n".join(example().matrix))
