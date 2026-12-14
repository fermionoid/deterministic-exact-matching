"""Generate a SAT search for a smallest counterexample to the two-pin question.

DIMACS output uses the standard library. Solving and optional proof output
require python-sat. This is an exponential finite check. See two-pins.md for
the symmetry reductions and their assumptions.
"""
import argparse
from functools import cache
from itertools import combinations
from pathlib import Path


def members(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


class Formula:
    def __init__(self, n, s):
        if n % 2 or not (3 <= s <= n//2 - 2):
            raise ValueError("Require n even and 3 <= s <= n/2 - 2")
        self.n, self.c = n, 2*s
        self.variables = 1
        self.clauses = [[1]]  # 1 denotes true

    def var(self):
        self.variables += 1
        return self.variables

    def add(self, *lits):
        if 1 not in lits:
            self.clauses.append([x for x in lits if x != -1])

    def conjunction(self, *lits):
        if -1 in lits:
            return -1
        rest = [x for x in lits if x != 1]
        if not rest:
            return 1
        if len(rest) == 1:
            return rest[0]
        y = self.var()
        for x in rest:
            self.add(-y, x)
        self.add(y, *(-x for x in rest))
        return y

    def either(self, *lits):
        return -self.conjunction(*(-x for x in lits))

    @cache
    def edge(self, a, b):
        """Three indicators for labels 0, 1, 2. All false means absent."""
        if a > b:
            return self.edge(b, a)
        if a ^ b == 1:
            return (1, -1, -1)
        if b < self.c:
            if a == 0 and b == self.c-1:
                return (-1, 1, -1)
            if b == a+1:
                return (1, -1, -1)
            if (b-a) % 2:
                return (-1, -1, -1)
        ans = (self.var(), self.var(), self.var())
        for x, y in combinations(ans, 2):
            self.add(-x, -y)
        return ans

    @cache
    def present(self, a, b):
        if a > b:
            return self.present(b, a)
        return self.either(*self.edge(a, b))

    @cache
    def residues(self, mask):
        """Three indicators for the sums of all PMs on the induced set."""
        if not mask:
            return (1, -1, -1)
        if mask.bit_count() == 2:
            return self.edge(*members(mask))
        v = next(members(mask))
        rest = mask ^ (1 << v)
        terms = [[], [], []]
        for u in members(rest):
            for i, x in enumerate(self.edge(v, u)):
                if x == -1:
                    continue
                table = self.residues(rest ^ (1 << u))
                for j, y in enumerate(table):
                    if y != -1:
                        terms[(i+j) % 3].append(self.conjunction(x, y))
        return tuple(self.either(*options) for options in terms)

    def symmetry(self):
        """Number the pairs outside the cycle by their first neighbour."""
        for a in range(self.c, self.n, 2):
            self.add(*(self.present(b, a) for b in range(a)))
            for b in range(a):
                earlier = [self.present(t, a) for t in range(b)]
                self.add(-self.present(b, a+1), *earlier, self.present(b, a))
                for colour in (1, 2):
                    self.add(-self.edge(b, a)[colour], *earlier)
                if a > self.c and b < a-2:
                    self.add(-self.present(b, a),
                             *(self.present(t, a-2) for t in range(b+1)))
        # Rotate or reflect the shortest cycle and, if necessary,
        # exchange the two matchings to start at an outside neighbour.
        self.add(self.present(0, self.c))

    def build(self):
        n = self.n
        full = (1 << n)-1
        for a, b in combinations(range(n), 2):
            self.present(a, b)
        self.symmetry()
        for a, b in combinations(range(n), 2):
            if a ^ b != 1:
                rest = full ^ (1 << a) ^ (1 << b)
                self.add(-self.present(a, b), *self.residues(rest))
        for part in range(0, 1 << n, 2):  # one side avoids vertex zero
            if part.bit_count() % 2:
                continue
            other = full ^ part
            p, q = self.residues(part), self.residues(other)
            for i in range(3):
                self.add(-p[i], -q[2-i])
            for mask, A, B in ((part, p, q), (other, q, p)):
                size = mask.bit_count()
                if size < self.c:
                    for x, y in combinations(A, 2):
                        for z in B:
                            self.add(-x, -y, -z)
                if size <= 4:
                    for i, x in enumerate(A):
                        for y in B:
                            for r in (0, 1):
                                self.add(-x, -y, B[(r-i) % 3])
        return self

    def write(self, path):
        with path.open("x", encoding="ascii") as out:
            print("p cnf", self.variables, len(self.clauses), file=out)
            for clause in self.clauses:
                print(*clause, 0, file=out)

    def witness(self, model):
        true = set(model)
        return [(a, b, i) for a, b in combinations(range(self.n), 2)
                for i, x in enumerate(self.edge(a, b)) if x in true]


def verify_witness(n, edges):
    """Check a SAT answer directly on the decoded graph, with no CNF."""
    @cache
    def possible(vertices):
        if not vertices:
            return {0}
        a = min(vertices)
        return {(w+r) % 3 for u, v, w in edges if u == a and v in vertices
                for r in possible(vertices-{u, v})}

    V = frozenset(range(n))
    if possible(V) != {0, 1}:
        raise ValueError("Bad counterexample: expected exactly 0 and 1")
    for k in (1, 2):
        for pins in combinations(edges, k):
            taken = {v for e in pins for v in e[:2]}
            if len(taken) == 2*k and len(possible(V-taken)) == 1:
                raise ValueError(f"Bad counterexample: certificate {pins}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="number of vertices")
    parser.add_argument("s", type=int, help="half the shortest nonzero cycle length")
    parser.add_argument("--cnf", type=Path, help="new DIMACS file")
    parser.add_argument("--solve", action="store_true")
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--proof", type=Path, help="new text proof file on UNSAT")
    args = parser.parse_args()
    if args.proof and not args.solve:
        parser.error("--proof requires --solve")
    f = Formula(args.n, args.s).build()
    print(args.n, args.s, f.variables, "variables", len(f.clauses), "clauses", flush=True)
    if args.cnf:
        f.write(args.cnf)
    if not args.solve:
        return
    from pysat.solvers import Solver
    with Solver(name=args.solver, bootstrap_with=f.clauses,
                with_proof=bool(args.proof)) as solver:
        result = solver.solve()
        if result is True:
            answer = f.witness(solver.get_model())
            verify_witness(args.n, answer)
            print("SAT", answer)
        elif result is False:
            print("UNSAT", flush=True)
            if args.proof:
                proof = solver.get_proof()
                if not proof:
                    raise RuntimeError("The backend did not supply a proof")
                with args.proof.open("x", encoding="ascii") as out:
                    for line in proof:
                        print(line, file=out)
        else:
            raise RuntimeError("Inconclusive SAT run")


if __name__ == "__main__":
    main()
