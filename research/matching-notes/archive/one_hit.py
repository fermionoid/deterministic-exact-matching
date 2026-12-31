"""Exact integer Pfaffian probes for section 9, using only Python 3.

The public solve() never infers NO just from failed heuristic probes. With no
a priori promise, "undecided" is possible. Edge indices follow the input order.
"""
from dataclasses import dataclass
from math import gcd, prod


@dataclass(frozen=True)
class Result:
    status: str
    witness: tuple = ()
    probes: int = 0
    reason: str = ""


def pfaffian(matrix):
    """Fraction-free skew-symmetric elimination. Does not change its argument."""
    a = [list(row) for row in matrix]
    n = len(a)
    if n % 2:
        return 0
    previous = sign = 1
    for i in range(0, n, 2):
        j = next((j for j in range(i+1, n) if a[i][j]), None)
        if j is None:
            return 0
        if j != i+1:
            a[j], a[i+1] = a[i+1], a[j]
            for row in a:
                row[j], row[i+1] = row[i+1], row[j]
            sign = -sign
        pivot = a[i][i+1]
        for u in range(i+2, n):
            for v in range(u+1, n):
                num = pivot*a[u][v] - a[i][u]*a[i+1][v] + a[i][v]*a[i+1][u]
                divisor = abs(previous)
                if divisor & (divisor-1) == 0:
                    if num & (divisor-1):
                        raise ArithmeticError("nonexact Pfaffian division")
                    z = num >> (divisor.bit_length()-1)
                    if previous < 0:
                        z = -z
                else:
                    z, rem = divmod(num, previous)
                    if rem:
                        raise ArithmeticError("nonexact Pfaffian division")
                a[u][v], a[v][u] = z, -z
        previous = pivot
    return previous*sign


def primes(count):
    """Generate the first count primes lazily."""
    found = []
    x = 2
    while len(found) < count:
        composite = False
        for p in found:
            if p*p > x:
                break
            if x % p == 0:
                composite = True
                break
        if not composite:
            found.append(x)
            yield x
        x += 1 if x == 2 else 2


def coefficient(z, index, bits):
    """Recover a signed digit. Every true coefficient has magnitude < radix/4."""
    if index < 0:
        return 0
    base = 1 << bits
    rounded = (z + (1 << (bits*index-1))) >> (bits*index) if index else z
    return (rounded+base//2) % base - base//2


def probe(n, edges, target, scores, flips=0):
    """Return edge indices or None. Bit i of flips negates edge i."""
    N = n//2
    if not n:
        return () if target == 0 else None
    if not (0 <= target <= N):
        return None
    # A common affine change preserves ties within each fixed-size subproblem.
    scores = list(scores)
    low = min(scores, default=0)
    step = 0
    for x in scores:
        step = gcd(step,x-low)
    scores = [(x-low)//(step or 1) for x in scores]
    bits = 3 + N*max(1, len(edges).bit_length())
    exps = [color+(N+1)*x for (_, _, color), x in zip(edges, scores)]
    a = [[0]*n for _ in range(n)]
    for i, ((u, v, _), degree) in enumerate(zip(edges, exps)):
        if u > v:
            u, v = v, u
        term = 1 << (degree*bits)
        if flips & (1 << i):
            term = -term
        a[u][v] += term
        a[v][u] -= term
    z = pfaffian(a)
    if z == 0:
        return None
    limit = (z.bit_length()+bits-1)//bits
    current = next((j for j in range(target, limit+1, N+1)
                    if coefficient(z, j, bits)), None)
    if current is None:
        return None
    remaining = list(range(n))
    match = []
    while remaining:
        root = remaining[0]
        for eid, (u, v, _) in enumerate(edges):
            if root not in (u, v):
                continue
            other = v if u == root else u
            need = current-exps[eid]
            if other not in remaining or need < 0:
                continue
            tail = [w for w in remaining if w not in (u,v)]
            value = pfaffian([[a[x][y] for y in tail] for x in tail])
            if coefficient(value, need, bits):
                match.append(eid)
                current = need
                remaining = tail
                break
        else:
            raise ArithmeticError("cofactor expansion failed")
    if (current or sorted(w for i in match for w in edges[i][:2]) != list(range(n))
            or sum(edges[i][2] for i in match) != target):
        raise ArithmeticError("invalid witness")
    return tuple(match)


def solve(n, edges, target, D=1, B=1, h=None, *, max_probes=None):
    """Search in a loopless graph with vertices 0..n-1, edges (u, v, red_bit).

    D and B control the search, not trusted promises. A completed search
    certifies NO if a simple degree bound implies the sparse condition;
    otherwise an external proof of section 9.1 is required for that inference.
    Large weights can make the packed integers impractical.
    """
    edges = list(edges)
    if n < 0 or D < 1 or B < 1 or not isinstance(target, int):
        raise ValueError("invalid parameters")
    if n % 2 or target < 0 or target > n//2:
        return Result("NO", reason="range")
    if n == 0:
        return Result("YES", reason="empty graph")
    degree = [0]*n
    for u, v, c in edges:
        if not (0 <= u < n and 0 <= v < n and u != v and c in (0,1)):
            raise ValueError("invalid edge")
        degree[u] += 1
        degree[v] += 1
    if min(degree) == 0:
        return Result("NO", reason="isolated vertex")
    m, N = len(edges), n//2
    h = [0]*m if h is None else list(h)
    if len(h) != m or any(not isinstance(x,int) or x < 0 for x in h):
        raise ValueError("invalid objective")
    calls = 0
    for p in primes(m*D+1):
        first = [x*(N*p+1)+pow(2,i,p) for i,x in enumerate(h)]
        for q in ((None,) if B == 1 else primes(m*(B*(B-1)//2)+1)):
            if max_probes is not None and calls >= max_probes:
                return Result("undecided", probes=calls, reason="probe cap")
            cost = first if q is None else [
                x*(N*q+1)+pow(2,i,q) for i,x in enumerate(first)]
            calls += 1
            matching = probe(n, edges, target, cost)
            if matching is not None:
                info = f"p={p}" if q is None else f"p={p}, q={q}"
                return Result("YES", matching, calls, info)
    # At each step branch on the least remaining vertex. The product of the
    # N largest original degrees bounds the leaves of this variable-arity tree.
    upper = prod(sorted(degree, reverse=True)[:N])
    if upper <= B or upper*(upper-1)//2 <= D:
        return Result("NO", probes=calls, reason="degree bound")
    return Result("undecided", probes=calls, reason="section 9 promise unverified")
