"""Section 101 with independent edge marks and nonnegative integer costs.

The given host is assumed bicritical. Only the marked matching drives the
cut chains. The actual costs enter the calculation at the leaves.
"""
if __package__:
    from .red_cover import _matching, _pieces
    from .red_chain import chain, slabs, spectrum
else:
    from red_cover import _matching, _pieces
    from red_chain import chain, slabs, spectrum


def _leaf(U, E, ids, cover, stats):
    """Assign each positive edge to one cover vertex and guess its payment.

    U and its complement must both admit perfect matchings. A surviving
    prefix of payments then extends to a host PM, so its sum is at most k.
    This tests that bound without computing a maximum-weight matching.
    """
    ids = tuple(i for i in ids if E[i][0] in U and E[i][1] in U)
    initial = _matching(U, E, ids)
    if 2 * len(initial) != len(U):
        return {}
    owner = {i: min(cover.intersection(E[i][:2])) for i in ids if E[i][2]}
    payers = sorted(set(owner.values()))
    answer = {}
    pending = [(0, 0, ids, initial)]
    while pending:
        depth, total, allowed, pm = pending.pop()
        stats["prefixes"] += 1
        if depth == len(payers):
            answer.setdefault(total, pm)
            continue
        v = payers[depth]
        free, groups = [], {}
        for i in allowed:
            if v not in E[i][:2]:
                free.append(i)
            else:
                amount = E[i][2] if owner.get(i) == v else 0
                groups.setdefault(amount, []).append(i)
        selected = next(i for i in pm if v in E[i][:2])
        for amount, incident in groups.items():
            keep = free + incident
            witness = pm if selected in incident else _matching(U, E, keep)
            if 2 * len(witness) == len(U):
                pending.append((depth + 1, total + amount, keep, witness))
    return answer


def host(n, E, F, bad, stats=None):
    """Map each attainable cost to a tuple of original input edge indices.

    E consists of (u,v,c) triples on vertices 0,...,n-1. Parallel edges
    are distinct, loops are ignored, and costs are nonnegative integers.
    F is a matching of edge indices, possibly zero-cost. Its endpoints
    together with the vertices bad must cover every positive nonloop edge.
    The caller supplies a bicritical host of even order at least four.
    """
    if not isinstance(n, int) or n < 4 or n % 2:
        raise ValueError("expected an even bicritical host of order at least four")
    E, F, bad = tuple(E), frozenset(F), frozenset(bad)
    V = frozenset(range(n))
    if any(not all(isinstance(x, int) for x in (u, v, c)) or
           u not in V or v not in V or c < 0 for u, v, c in E):
        raise ValueError("invalid vertex or edge cost")
    if not bad <= V or any(not isinstance(i, int) or not 0 <= i < len(E) for i in F):
        raise ValueError("invalid extra cover vertex or marked edge index")
    ids = tuple(i for i, (u, v, _) in enumerate(E) if u != v)
    ends = frozenset(v for i in F for v in E[i][:2])
    cover = ends | bad
    if len(ends) != 2 * len(F):
        raise ValueError("marked edges must form a loopless matching")
    if any(E[i][2] and cover.isdisjoint(E[i][:2]) for i in ids):
        raise ValueError("positive edge outside the supplied cover")
    perfect = _matching(V, E, ids)
    if 2 * len(perfect) != n:
        raise ValueError("host has no perfect matching")

    # Extra cover vertices must remain eligible when extending F.
    fixed = tuple(sorted(F)) + _matching(V - ends, E, ids)
    info = {"holes": n - 2 * len(fixed), "marks": len(F), "bad": len(bad),
            "cuts": 0, "sum retained": 0, "cover bound": len(bad),
            "max cover": 0, "prefixes": 0, "queries": 0}
    plans = []
    for N, marks in _pieces(n, E, F, perfect, fixed):
        if N is None:
            info["cover bound"] += 2 * len(marks)
            continue
        labels = tuple((u, v, int(i in marks)) for i, (u, v, _) in enumerate(E))
        retained, cuts = chain(n, labels, N)
        info["sum retained"] += retained
        info["cover bound"] += min(2 * len(marks), 8 * retained + 2)
        info["cuts"] += len(cuts)
        if cuts:
            plans.append(cuts)
    info["active chains"] = len(plans)

    # Build the memoized recursion in layers to avoid a Python stack
    # dependency on the number of disjoint augmenting paths.
    layers = [{V}]
    for cuts in plans:
        pieces = [piece for arcs in slabs(n, cuts) for _, _, piece in arcs if piece]
        below = set()
        for U in layers[-1]:
            for piece in pieces:
                W = U & piece
                if W and len(W) % 2 == 0:
                    below.add(W)
        layers.append(below)
    info["queries"] = sum(map(len, layers))
    values = {}
    for U in layers[-1]:
        size = len(cover & U)
        info["max cover"] = max(info["max cover"], size)
        if size > info["cover bound"]:
            raise AssertionError("cut chains left too many cover vertices")
        # Only leaves extendible to the whole host can matter at the root.
        if U != V and 2 * len(_matching(V - U, E, ids)) != n - len(U):
            continue
        values[U] = _leaf(U, E, ids, cover, info)
    for j in reversed(range(len(plans))):
        values[frozenset()] = {0: ()}
        values = {U: spectrum(n, plans[j], lambda W: values.get(W, {}), within=U)
                  for U in layers[j]}
    answer = values[V]
    if not answer:
        raise AssertionError("lost all perfect matchings of the host")
    for cost, choice in answer.items():
        if (len(choice) * 2 != n or
                any(not 0 <= i < len(E) for i in choice) or
                {v for i in choice for v in E[i][:2]} != V or
                sum(E[i][2] for i in choice) != cost):
            raise AssertionError("invalid lifted host matching or cost")
    if stats is not None:
        stats.update(info)
    return answer
