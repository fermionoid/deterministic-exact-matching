"""Cross-check three exact methods on small inputs. No third-party modules."""
from collections import Counter
import json
from math import factorial
from pathlib import Path

from affine_family import CORE, expanded, family, sizes
from interpolate import count_and_witness, polynomial
from verify_affine import (GRAPH, check, det_coefficient, hall_slack, matchings,
                           sign, weighted_sum)

HERE = Path(__file__).resolve().parent


def expand_enough(graph, d):
    """Check the Hall bound for every nonempty row set by bit masks."""
    n = len(graph)
    bits = [sum(1 << j for j, c in enumerate(row) if c != ".") for row in graph]
    neighbors = [0] * (1 << n)
    for s in range(1, 1 << n):
        low = s & -s
        neighbors[s] = neighbors[s-low] | bits[low.bit_length()-1]
        if neighbors[s].bit_count() < min(n, s.bit_count()+d):
            return False
    return True


def verify(name, rows, r, expected):
    n = len(rows)
    check(hall_slack(rows) >= 2 and hall_slack(tuple(zip(*rows))) >= 2, name)
    for action, graph in [("original", rows), ("swapped", (rows[1], rows[0], *rows[2:]))]:
        perms = list(matchings(graph, r))
        signs = Counter(map(sign, perms))
        count, witness = count_and_witness(graph, r)
        check(count == len(perms) == expected and witness in perms, "count or witness")
        left = weighted_sum(perms, range(n))
        right = polynomial(graph, r)
        check(left == right, "permutation and interpolation coefficients disagree")
        check(sum(right) == det_coefficient(graph, range(n), r, 1), "signed DP")
        if action == "original":
            check(not any(right), "original polynomial")
        else:
            check(sum(right) != 0, "row-swap control")
        print(f"{name} {action}  r={r}  {count} matchings (+{signs[1]}, -{signs[-1]})"
              f"  {len(right)} coefficients agree  zero={not any(right)}  t=1 gives {sum(right)}")


def examples():
    for path, n, expected in [("seven.json", 7, 8), ("eight.json", 8, 12)]:
        data = json.loads((HERE / path).read_text(encoding="utf-8"))
        rows = tuple(data["rows"])
        check(len(rows) == n and data["red_target"] == 1, "input parameters")
        if n == 7:
            check(rows == CORE, "wrong core")
        verify(path, rows, 1, expected)
    task = HERE.parent / "tasks" / "EM-01.json"
    if task.exists():
        data = json.loads(task.read_text(encoding="utf-8"))
        check(tuple(data["rows"]) == GRAPH and data["red_target"] == 2, "EM-01 input")
    verify("EM-01", GRAPH, 2, 192)


def grid():
    """Use the counting and determinant route on factorial-size examples."""
    for make, start in [(family, 7), (expanded, 11)]:
        runs = 0
        for n in range(start, 16):
            d, tail = (2, n-7) if make == family else sizes(n)[1:]
            for r in range(1, n):
                graph = make(n, r)
                key = f"{make.__name__} n={n} r={r}"
                check(expand_enough(graph, d) and expand_enough(tuple(zip(*graph)), d), key)
                count, perm = count_and_witness(graph, r)
                check(count == 8*factorial(tail) and sorted(perm) == list(range(n)), key)
                marks = [graph[i][j] for i, j in enumerate(perm)]
                check("." not in marks and marks.count("R") == r, key)
                check(not any(polynomial(graph, r)), key)
                swapped = (graph[1], graph[0], *graph[2:])
                check(det_coefficient(swapped, range(n), r, 1) != 0, key)
                runs += 1
        print(f"{make.__name__}  {runs} cases through n=15 passed", flush=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", action="store_true", help="also run two finite grids")
    args = parser.parse_args()
    examples()
    if args.grid:
        grid()
