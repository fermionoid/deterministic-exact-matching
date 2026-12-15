"""Reproduce the dynamic tables and direct tests of all three cut types."""

from collections import Counter
from itertools import product, combinations
from math import comb
from random import Random
import decision
from decision_cases import bottleneck, corridor, shutters, two_pools, generate
import learned_cuts as c
from verify_decision import sample, table, valid


def replay(graph, want, stats, *, complete=True, **kwargs):
    result = c.solve(graph, **kwargs)
    status = result["verdict"]
    if status == "unknown":
        assert not complete and not c.verify(graph, result)
    else:
        assert status == want, (status, want, graph)
        assert c.verify(graph, result)
        if status == "yes":
            assert valid(graph, result["witness"])
    stats[status] += 1
    stats["queries"] += 1
    stats["max_width"] = max(result["stats"]["width"], stats["max_width"])
    stats["max_trials"] = max(result["stats"]["trials"], stats["max_trials"])
    stats["records"] += len(result["cuts"])
    stats["sweeps"] += sum(k == "sweep" for k, V in result["cuts"])
    return result


def verify_table(i, stats):
    # No use of the transition code to build the reference state set.
    rng = Random(604750 + i)
    n = rng.choice((4, 6, 8))
    E = [(j, j + 1, 0) for j in range(0, n, 2)]
    for u, v in combinations(range(n), 2):
        if rng.random() < 0.17:
            E.append((u, v, 0))
    for j in range(rng.randrange(2, 11)):
        u, v = rng.sample(range(n), 2)
        E.append((u, v, rng.randrange(1, 5)))
    model = c.Model(dict(n=n, edges=E, r=rng.randrange(11)))
    cuts = []
    for _ in range(rng.randrange(5)):
        kind = rng.choice(("star", "odd", "boundary"))
        vertices = rng.sample(range(n), 1 if kind == "star" else rng.randint(1, n))
        cuts.append((kind, vertices))
    rules = [model.rule(C) for C in cuts]
    ref = set()
    support = set()
    for b in product((0, 1), repeat=len(model.weights)):
        bits = sum(a << j for j, a in enumerate(b))
        if sum(q * w for q, w in zip(b, model.weights)) != model.target:
            continue
        hit = Counter(v for j in model.selected(bits) for v in model.edges[j][:2])
        ok = True
        for (kind, vertices), rule in zip(cuts, rules):
            U = set(vertices)
            B = {v for u in U for v in model.adj[u]} - U
            rest = set(U)
            components = []
            while rest:
                todo = [rest.pop()]
                for a in todo:
                    more = {b for b in model.adj[a] if b in rest}
                    rest -= more
                    todo += list(more)
                components.append(todo)
            inside = sum(hit[v] for v in U)
            outside = sum(hit[v] for v in B)
            if kind == "star":
                bad = inside > 1
            elif kind == "boundary":
                bad = sum(
                    sum(1 - hit[v] for v in row) % 2 for row in components
                ) + outside > len(B)
            else:
                bad = sum(len(row) % 2 for row in components) + outside > len(B) + inside
            assert bad == rule.rejects(bits)
            stats["rule_values"] += 1
            if bad:
                ok = False
        if ok:
            ref.add(bits)
            support.update((u, v) for u, v in model.locations if not hit[u] and not hit[v])
    sol = c.candidate(model, rules, {})
    if not ref:
        assert sol is None
    else:
        assert sol[0] in ref
        assert {pair for k, pair in enumerate(model.locations) if sol[1] >> k & 1} == support
        stats["nonempty_support_tables"] += 1
    stats["compared_selections"] += len(ref)


def check_gate_core(a, b, stats):
    graph = shutters(1)
    D = c.Model(graph)
    options = []
    for S in combinations(range(1, 7), 3):
        # A costly internal path is identified by any red endpoint at
        # column i. For a direct red edge to column 7+i the bit is separate.
        slots = {D.slot[D.red[0][0]]}
        slots.update(D.slot[D.red[i if i in S else 7 + i][0]] for i in range(1, 7))
        bits = sum(1 << i for i in slots)
        assert sum(D.weights[i] for i in slots) == D.target
        options.append(bits)
    assert len(set(options)) == 20
    for bits in range(a, b):
        if not bits:
            continue
        U = [j for j in range(14) if bits >> j & 1]
        for kind in ("boundary", "odd"):
            rule = D.rule((kind, U))
            assert sum(rule.rejects(x) for x in options) <= 1
            stats["core_inequalities"] += 1


def run(family, start, stop):
    tag = family.removeprefix("cuts_")
    out = Counter()
    examples = {}
    if tag == "core":
        check_gate_core(start, stop, out)
        out["cases"] = stop - start
        return dict(out), examples
    for i in range(start, stop):
        out["cases"] += 1
        if tag == "tables":
            verify_table(i, out)
        elif tag in ("four", "six", "general", "nonnegative"):
            n, E = sample("general" if tag == "nonnegative" else tag, i)
            if tag == "nonnegative":
                rng = Random(8121 + i)
                E = [(a, b, (rng.randint(0, 5) if w else 0)) for a, b, w in E]
            truth = table(n, E)
            for r in range((n // 2) * (5 if tag == "nonnegative" else 1) + 1):
                graph = dict(n=n, edges=E, r=r)
                expected = "yes" if r in truth else "no"
                limited = tag in ("general", "nonnegative")
                z = replay(
                    graph,
                    expected,
                    out,
                    bounded=limited,
                    complete=not limited,
                    width=1800 if limited else None,
                    rounds=32 if limited else None,
                )
                if z["verdict"] == "unknown":
                    examples.setdefault("first", [i, n, r])
        elif tag == "special":
            if i == 0:
                q = two_pools()
            elif i == 1:
                q = generate("budget")
            elif i <= 9:
                q = shutters(i - 1)
            elif i <= 13:
                q = corridor(i - 8)
            else:
                q = bottleneck(i - 13)
            for r in range(q["r"] - 1, q["r"] + 2):
                z = replay(dict(q, r=r), "no" if r == q["r"] else "yes", out, bounded=True)
                if r == q["r"] and 2 <= i <= 9:
                    assert z["stats"]["trials"] == 1
                    assert sum(k == "sweep" for k, V in z["cuts"]) == 2
            if i <= 1:
                z = decision.solve(q, exact=False)
                assert z["verdict"] == "no"
        elif tag == "linear":
            q = bottleneck(i + 1)
            ref = comb(4 * i + 3, 2 * i + 2)
            result = replay(q, "no", out, parity=False, sweep=False)
            assert result["stats"]["trials"] == ref
            par = replay(q, "no", out, sweep=False)
            assert par["stats"]["trials"] == 1
        else:
            raise ValueError(family)
    return dict(out), examples


RANGES = {
    "cuts_four": 4096,
    "cuts_six": 32768,
    "cuts_general": 500,
    "cuts_nonnegative": 180,
    "cuts_tables": 1500,
    "cuts_special": 17,
    "cuts_core": 16384,
    "cuts_linear": 2,
}


if __name__ == "__main__":
    import argparse
    import json

    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--family", choices=RANGES)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int)
    args = parser.parse_args()
    for f in [args.family] if args.family else RANGES:
        end = args.stop if args.stop is not None else RANGES[f]
        if not 0 <= args.start <= end <= RANGES[f]:
            parser.error("range outside test group")
        count, examples = run(f, args.start, end)
        print(
            json.dumps(
                {
                    "family": f,
                    "start": args.start,
                    "stop": end,
                    "counts": count,
                    "examples": examples,
                },
                sort_keys=True,
            ),
            flush=True,
        )
