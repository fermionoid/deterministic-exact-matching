"""Exact red-count intervals from disjoint alternating cycles. No randomness."""
from typing import NamedTuple


class Move(NamedTuple):
    sites: tuple
    edges: tuple
    gain: int


def split_arcs(path, arcs):
    """Split a closed directed walk into simple cycles. Parallel arcs keep their IDs."""
    start = arcs[path[0]][0]
    vertices, stack, pos = [start], [], {start: 0}
    for e in path:
        u, v, _ = arcs[e]
        assert u == vertices[-1]
        stack.append(e)
        if v not in pos:
            pos[v] = len(vertices)
            vertices.append(v)
            continue
        k = pos[v]
        chunk = tuple(stack[k:])
        yield Move(tuple(vertices[k:]), chunk, sum(arcs[f][2] for f in chunk))
        for z in vertices[k+1:]:
            del pos[z]
        del vertices[k+1:]
        del stack[k:]
    assert not stack


def accepts(t, kind):
    # 1 and -1 stand for a sign test, d>=2 for nonzero modulo d.
    return t * kind > 0 if kind in (1, -1) else t % kind != 0


def directed_oracle(n, arcs):
    """arcs[e] = (tail_position, head_position, red_increment)."""
    def ask(forbidden, s, kind):
        out = [[] for _ in range(n)]
        for e, (i, j, _) in enumerate(arcs):
            if i not in forbidden and j not in forbidden:
                out[i].append(e)
        for u in range(n):
            if not out[u]:
                continue
            dp = {(u, 0): ()}
            for _ in range(s):
                nxt = {}
                for (v, gain), path in dp.items():
                    for e in out[v]:
                        _, w, a = arcs[e]
                        t = gain + a
                        if kind > 1:
                            t %= kind
                        if (w, t) in nxt:
                            continue
                        walk = path + (e,)
                        if w == u and accepts(t, kind):
                            return next(c for c in split_arcs(walk, arcs) if accepts(c.gain, kind))
                        nxt[w, t] = walk
                dp = nxt
                if not dp:
                    break
        return None
    return ask


def populations(k):
    return bin(k).count('1')


def basis_extend(mask, inds, size):
    for j in range(size):
        bit = 1 << j
        if not mask & bit:
            yield mask | bit, inds[j] * (-1 if populations(mask >> j) % 2 else 1)


def general_oracle(base, other):
    """Base edge i is (2*i,2*i+1), with red bit base[i]. other[e] = (u,v,red)."""
    n = len(base)
    def ask(forbidden, s, kind):
        out = [[] for _ in range(2*n)]
        for e, (a, b, w) in enumerate(other):
            if (a >> 1) in forbidden or (b >> 1) in forbidden:
                continue
            for u, v in ((a, b), (b, a)):
                out[u].append((v ^ 1, w - base[u >> 1], e))
        vectors = [[(i+1)**j for j in range(s)] for i in range(n)]

        def extend(poly, i):
            # Keep two exterior products separately. The omitted shuffle sign
            # is constant on each length. A path contributes a squared minor.
            res = {}
            for (a, b), c in poly.items():
                for aa, ca in basis_extend(a, vectors[i], s):
                    for bb, cb in basis_extend(b, vectors[i], s):
                        key = aa, bb
                        res[key] = res.get(key, 0) + c * ca * cb
            return {key: z for key, z in res.items() if z}

        def has_suffix(poly, positions):
            for i in positions:
                poly = extend(poly, i)
                if not poly:
                    return False
            return True

        for u in range(2*n):
            if not out[u]:
                continue
            layers = [{(u, 0): {(0, 0): 1}}]
            for h in range(1, s+1):
                nxt = {}
                for (v, t), poly in layers[-1].items():
                    d = extend(poly, v >> 1)
                    if not d:
                        continue
                    for w, a, _ in out[v]:
                        entry = nxt.setdefault((w, t+a), {})
                        for ij, value in d.items():
                            entry[ij] = entry.get(ij, 0) + value
                layers.append(nxt)
                if not nxt:
                    break
                mask = (1 << h) - 1
                for (w, gain), poly in nxt.items():
                    if w != u or not accepts(gain, kind) or not poly.get((mask, mask)):
                        continue
                    node, t = w, gain
                    edges, positions = [], []
                    for prev in reversed(layers[:-1]):
                        found = False
                        for (v, tg), d in prev.items():
                            for j, a, e in out[v]:
                                if j == node and tg+a == t and has_suffix(d, [v >> 1]+positions):
                                    positions.insert(0, v >> 1)
                                    edges.insert(0, e)
                                    node, t = v, tg
                                    found = True
                                    break
                            if found:
                                break
                        assert found
                    assert node == u and t == 0
                    return Move(tuple(positions), tuple(edges), gain)
        return None
    return ask


def harvest(ask, s, window=None):
    """Return the witnesses, disjoint moves, touched positions and stop reason.

    'full', 'nonnegative', 'nonpositive', or 'periodic' with the period d.
    An unrepresented count is never in itself a negative answer for the graph.
    """
    H = s if window is None else window
    if not 1 <= s <= H:
        raise ValueError("need 1 <= s <= window")
    sums = {0: ()}
    moves, used = [], set()
    for _ in range(2*H+1):
        R = {t: v for t, v in sums.items() if -H <= t <= H}
        if len(R) == 2*H + 1:
            return R, moves, used, 'full', 1
        pos = ask(used, s, 1)
        if pos is None:
            return R, moves, used, 'nonpositive', None
        neg = ask(used, s, -1)
        if neg is None:
            return R, moves, used, 'nonnegative', None
        move = next((c for c in (pos, neg) if any(
            -H <= t+c.gain <= H and t+c.gain not in R for t in R)), None)
        if move is None:
            from math import gcd
            g = gcd(pos.gain, -neg.gain)
            B = {t % g for t in R}
            d = next(k for k in range(1, g+1) if all((t+k) % g in B for t in B))
            assert d > 1
            move = ask(used, s, d)
            if move is None:
                return R, moves, used, 'periodic', d
        assert (1 <= len(move.sites) <= s and len(set(move.sites)) == len(move.sites)
                and not used.intersection(move.sites) and 0 < abs(move.gain) <= s)
        assert any(-H <= t + move.gain <= H and t+move.gain not in R for t in R)
        used.update(move.sites)
        additions = {t+move.gain: idx+(len(moves),) for t, idx in sums.items()}
        sums.update(additions)
        moves.append(move)
    raise AssertionError("each chosen move has to add a new central value")


def matching(base, other, moves, idx):
    touched = {i for j in idx for i in moves[j].sites}
    result = [(2*i, 2*i+1, b) for i, b in enumerate(base) if i not in touched]
    result.extend(other[e] for j in idx for e in moves[j].edges)
    assert sorted(u for a, b, _ in result for u in (a, b)) == list(range(2*len(base)))
    assert sum(t for _, _, t in result) == sum(base) + sum(moves[j].gain for j in idx)
    return result
