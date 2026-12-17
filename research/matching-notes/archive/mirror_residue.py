"""Exact perfect-matching residues from sparse exceptions on undirected graphs."""
from itertools import combinations

if __package__:
    from .unweighted import maximum
else:
    from unweighted import maximum


def _potentials(adj, removed, q, t):
    """Solve phi[u]+phi[v]=t-w on every retained edge, with a common t."""
    sign = [0] * len(adj)
    phi = [0] * len(adj)
    for root in range(len(adj)):
        if sign[root]:
            continue
        # Until the component is complete, phi[v] is the constant part of
        # sign[v]*r + phi[v], where r is this component's unknown root value.
        sign[root] = 1
        vertices = [root]
        twice = None
        for u in vertices:
            for v, w, e in adj[u]:
                if e in removed:
                    continue
                if not sign[v]:
                    sign[v] = -sign[u]
                    phi[v] = (t - w - phi[u]) % q
                    vertices.append(v)
                else:
                    gap = (t - w - phi[u] - phi[v]) % q
                    if sign[u] != sign[v]:
                        if gap:
                            return None
                    else:
                        # Each odd cycle imposes one equation 2r=c (mod q).
                        c = (sign[u] * gap) % q
                        if twice is not None and twice != c:
                            return None
                        twice = c
        if twice is not None:
            if twice % 2:
                if q % 2 == 0:
                    return None
                twice += q
            r = twice // 2
            for v in vertices:
                phi[v] = (phi[v] + sign[v] * r) % q
    return phi


def _complete(n, E, allowed, forced):
    blocked = {v for e in forced for v in E[e][:2]}
    if len(blocked) != 2 * len(forced):
        return None
    free = [v for v in range(n) if v not in blocked]
    label = {v: i for i, v in enumerate(free)}
    ids, pairs = [], []
    for e in allowed:
        u, v, _ = E[e]
        if u in label and v in label:
            ids.append(e)
            pairs.append((label[u], label[v]))
    matching = maximum(len(free), pairs)
    if 2 * len(matching) != len(free):
        return None
    return tuple(sorted(forced + tuple(ids[i] for i in matching)))


def sparse(n, edges, q, s):
    """Return {residue: tuple of original edge ids} for perfect matchings.

    Vertices are 0..n-1, n even. Each (u,v,w) has an integer weight. Loops
    are ignored and parallel copies keep their IDs. Return None iff more
    than s exceptions are needed to make w=t-phi[u]-phi[v] modulo q.
    An empty dict certifies that the graph has no perfect matching.
    """
    if not isinstance(n, int) or n < 0 or n % 2:
        raise ValueError("expected a nonnegative even vertex count")
    if not isinstance(q, int) or q <= 0:
        raise ValueError("expected a positive integer modulus")
    if not isinstance(s, int) or s < 0:
        raise ValueError("expected a nonnegative integer exception budget")
    E = tuple(edges)
    adj = [[] for _ in range(n)]
    active = []
    for e, (u, v, w) in enumerate(E):
        if not (isinstance(u, int) and 0 <= u < n and
                isinstance(v, int) and 0 <= v < n and isinstance(w, int)):
            raise ValueError("invalid weighted graph")
        if u != v:
            active.append(e)
            adj[u].append((v, w % q, e))
            adj[v].append((u, w % q, e))
    # A common shift phi += a replaces t by t+2a, so only representatives
    # modulo gcd(2,q) need testing, even for a very large binary modulus.
    for size in range(min(s, len(active)) + 1):
        for F in combinations(active, size):
            removed = set(F)
            for t in ((0,) if q % 2 else (0, 1)):
                phi = _potentials(adj, removed, q, t)
                if phi is not None:
                    break
            else:
                continue
            # Once the exceptional edges in a PM are fixed, all completions
            # have the same weight modulo q. Forbid every other exception.
            allowed = [e for e in active if e not in removed]
            offset = (n // 2 * t - sum(phi)) % q
            delta = {e: (E[e][2] - t + phi[E[e][0]] + phi[E[e][1]]) % q
                     for e in F}
            out = {}
            for count in range(size + 1):
                for forced in combinations(F, count):
                    residue = (offset + sum(delta[e] for e in forced)) % q
                    if residue not in out:
                        M = _complete(n, E, allowed, forced)
                        if M is not None:
                            out[residue] = M
            return out
    return None
