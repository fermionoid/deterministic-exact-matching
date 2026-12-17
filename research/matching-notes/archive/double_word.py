"""A single double occurrence word for exact matching (see double_word.md).
Positions, letters, vertices and edge IDs start at zero.
"""
from dataclasses import dataclass
from operator import index
from odd_permutation import paths, reduce_graph, edge


def _proper(letters, n):
    s = tuple(map(index, letters))
    if len(set(s)) != len(s) or any(not 0 <= k < n for k in s):
        raise ValueError("invalid letter IDs")
    return frozenset(s)


def dominoes(word, deleted):
    """None if impossible. Otherwise return starting positions of the path edges."""
    pairs = []
    left = None
    for j, a in enumerate(word):
        if a in deleted:
            if left is None:
                left = j
            else:
                pairs.append(left)
                left = None
        elif left is not None:
            return None
    return None if left is not None else tuple(pairs)


def interleaves(pi, kept):
    """Use with zero-based permutations. Positions in kept are first-parity indices."""
    X = sorted(kept)
    V = sorted(pi[x] for x in X)
    return all(u <= v < w for u, v, w in zip(X, V, X[1:] + [len(pi)]))


def _parts(n, edges):
    adj = [[] for _ in range(n)]
    for u, v, _ in edges:
        adj[u].append(v)
        adj[v].append(u)
    colors = [None] * n
    bad = False
    for start in range(n):
        if colors[start] is not None:
            continue
        colors[start] = 0
        queue = [start]
        for u in queue:
            for v in adj[u]:
                if colors[v] is None:
                    colors[v] = colors[u] ^ 1
                    queue.append(v)
                elif colors[v] == colors[u]:
                    return None
        if 2 * sum(colors[v] for v in queue) != len(queue):
            bad = True
    return () if bad else tuple(colors)


def _order(components, side):
    if side is None:
        return components
    out, odd = [], [[], []]
    for seq in components:
        if len(seq) % 2:
            odd[side[seq[0]]].append(seq)
        else:
            out.append(seq[::-1] if side[seq[0]] else seq)
    assert len(odd[0]) == len(odd[1])
    for p, q in zip(*odd):
        out.extend([p, q])
    return out


@dataclass(frozen=True)
class Word:
    word: tuple
    d: int
    core: object
    gap: int

    @property
    def size(self):
        return len(self.word)//2

    def lift(self, ids):
        """Return the letters to delete, for an original matching given by edge IDs."""
        if self.core.trivial:
            if tuple(ids) or self.core.instance.target:
                raise ValueError("no such matching")
            mapped = (0,)
        else:
            lookup = {e: j for j, e in enumerate(self.core.original_ids)}
            ids = tuple(map(index, ids))
            if any(e not in lookup for e in ids):
                raise ValueError("unknown edge or loop")
            mapped = (lookup[e] for e in ids)
        return self.core.instance.lift_core(mapped)

    def project(self, deleted):
        D = _proper(deleted, self.size)
        if len(D) != self.d:
            raise ValueError("wrong number of deleted letters")
        P = dominoes(self.word, D)
        if P is None:
            raise ValueError("odd run")
        pairs = [edge(self.word[i], self.word[i+1]) for i in P]
        J = self.core.instance.recover(pairs)
        return () if self.core.trivial else tuple(sorted(self.core.original_ids[j] for j in J))

    def permutation(self):
        """Return (permutation, number of retained letters) for bipartite words."""
        odds = {a: j for j, a in enumerate(self.word[1::2])}
        if len(odds) < self.size:
            raise ValueError("not a bipartite word")
        return tuple(odds[a] for a in self.word[::2]), self.size-self.d

    def project_positions(self, kept):
        S = _proper(kept, self.size)
        perm, t = self.permutation()
        if len(S) != t or not interleaves(perm, S):
            raise ValueError("not a solution of the permutation problem")
        return self.project(set(self.word) - {self.word[2*i] for i in S})


def build_word(n, edges, r):
    core = reduce_graph(n, edges, r)
    inst = core.instance
    color = _parts(inst.n, inst.edges)
    if color == ():
        core = reduce_graph(1, [], 0)
        inst = core.instance
        color = (0, 1)
    w = 2*inst.q + 1
    h = w*inst.n  # exclude the isolated odd-circle label
    A, B = inst.A, inst.B
    side = None
    if color is not None:
        ends = [[(v+1)*w-1 for v in range(inst.n) if color[v] == s] for s in (0,1)]
        B = tuple((a,b) for a,b in B if a%w != w-1 or b%w != w-1) + tuple(zip(*ends))
        side = tuple(color[i//w] ^ (i % w % 2) for i in range(h))
    # Two occurrences are distinguished temporarily, A in [0,h), B in [h,2h).
    C = list(paths(h,A)) + [tuple(x+h for x in row) for row in paths(h,B)]
    if side is not None:
        side = side + tuple(b^1 for b in side)
    C = _order(C, side)
    L = 2*inst.t + 3
    W = []
    a = h
    for j, row in enumerate(C):
        if j:
            for i in range(L):
                W.extend([a+i, a+(i-1)%L])
            a += L
        if side is not None:
            assert all(side[v] == (len(W)+k)%2 for k,v in enumerate(row))
        W.extend(v%h for v in row)
    return Word(tuple(W), inst.t, core, L)
