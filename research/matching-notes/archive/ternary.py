"""Section 18.3. Certified partial exact solver on bipartite red/blue graphs."""
from itertools import permutations

from mod_three import residues, find_matching, _orient
from one_hit import Result


def edge_labels(n, edges):
    """For each edge, all residues of matchings containing it."""
    labels = []
    for a, b, w in edges:
        row = {v:i for i,v in enumerate(sorted(set(range(n))-{a,b}))}
        rest = [(row[u],row[v],z) for u,v,z in edges if u in row and v in row]
        labels.append({(x+w)%3 for x in residues(n-2,rest)})
    return labels


def reachable(start, adj, excluded=None):
    todo, seen = [start], {start}
    for i in todo:
        for j in adj[i]:
            if j != excluded and j not in seen:
                seen.add(j)
                todo.append(j)
    return seen


def cores(n, edges, target):
    """Yield projections to terminal 3-by-3 factors, retaining edge IDs."""
    _, _, pairs = _orient(n, edges)
    ids = find_matching(n, edges, target)
    owner = {pairs[e][1]:pairs[e][0] for e in ids}
    digraph = {i:(u,owner[v]) for i,(u,v) in enumerate(pairs)}
    adj = {u:set() for u in owner.values()}
    for u,v in digraph.values():
        adj[u].add(v)
    todo = []
    remain = set(adj)
    while remain:
        comp = reachable(min(remain), adj)
        # All original edges are usable, so no arcs leave their SCC.
        todo.append((comp, {i:a for i,a in digraph.items() if a[0] in comp}))
        remain -= comp
    while todo:
        vs, arcs = todo.pop()
        if len(vs)<3:
            continue
        if len(vs)==3 and len(set(arcs.values()))==9:
            yield vs, arcs
            continue
        adj = {u:set() for u in vs}
        for u,v in arcs.values():
            adj[u].add(v)
        for t in sorted(vs):
            part = min((reachable(u,adj,t) for u in sorted(vs-{t})), key=len)
            if len(part)==len(vs)-1:
                continue
            # part has no outgoing arcs except possibly to t. Contract
            # the balanced matching pairs, keeping t in both factors.
            todo.append((part|{t}, {i:(u if u in part else t,v)
                                    for i,(u,v) in arcs.items() if v in part|{t}}))
            todo.append((vs-part, {i:(u,v if v not in part else t)
                                   for i,(u,v) in arcs.items() if u not in part}))
            break


def fiber(n, edges, t):
    """All matchings in residue t covered by at most three subgraphs.

    Precondition: at most two residues occur. Return subsets of edge IDs.
    """
    labels = edge_labels(n, edges)
    keep = [i for i,S in enumerate(labels) if t in S]
    if not keep:
        return []
    active = [edges[i] for i in keep]
    if residues(n,active)=={t}:
        return [keep]
    for vs, arcs in cores(n,active,t):
        answer = []
        for perm in permutations(sorted(vs)):
            p = dict(zip(sorted(vs), perm))
            allowed = [i for i in range(len(active))
                       if i not in arcs or p[arcs[i][0]]==arcs[i][1]]
            possible = residues(n,[active[i] for i in allowed])
            if t in possible:
                if possible!={t}:
                    break
                answer.append([keep[i] for i in allowed])
        else:
            if 0<len(answer)<=3:
                return answer
    raise ArithmeticError("missing six-group factor for a two-residue graph")


def branches(n, edges, t):
    """None means this reduction does not apply."""
    labels = edge_labels(n,edges)
    keep = [i for i,S in enumerate(labels) if t in S]
    if not keep:
        return []
    possible = residues(n,[edges[e] for e in keep])
    if len(possible)<3:
        parts = [keep]
    else:
        for v in range(n):
            star = [e for e in keep if v in edges[e][:2]]
            if all(len(labels[e])<3 for e in star):
                groups = {e:int((t+2)%3 in labels[e]) for e in star}
                parts = [[e for e in keep if e not in groups or groups[e]==i]
                         for i in sorted(set(groups.values()))]
                break
        else:
            return None
    result = []
    for part in parts:
        for block in fiber(n,[edges[i] for i in part],t):
            result.append([part[i] for i in block])
    return result


def divide(n, edges, target):
    """All complete matchings must already be in the target residue."""
    _,_, pairs = _orient(n,edges)
    adj = [[] for _ in range(n)]
    for (u,v),(_,_,w) in zip(pairs,edges):
        adj[u].append((v,w))
        adj[v].append((u,w))
    p = [None]*n
    for i in range(n):
        if p[i] is not None:
            continue
        p[i] = 0
        queue = [i]
        for u in queue:
            for v,w in adj[u]:
                a = (w-p[u])%3
                if p[v] is None:
                    p[v] = a
                    queue.append(v)
                elif a!=p[v]:
                    raise ArithmeticError("nonconstant edge labels after filtering")
    if (target-sum(p))%3:
        raise ArithmeticError("wrong residue after filtering")
    return ([(u,v,(w-p[u]-p[v])//3) for u,v,w in edges], (target-sum(p))//3)


def solve(n, edges, target):
    """Return YES with original edge indices, NO, or undecided."""
    edges = list(edges)
    if not isinstance(target,int) or any(w not in (0,1) for _,_,w in edges):
        raise ValueError("integer target and binary colors required")
    _orient(n, edges)
    if n%2 or not 0<=target<=n//2:
        return Result("NO")
    if not n:
        return Result("YES")

    def visit(E, r, original, modulus):
        t = r%3
        if t not in residues(n,E):
            return Result("NO")
        ids = find_matching(n,E,t)
        if sum(E[i][2] for i in ids)==r:
            return Result("YES", tuple(original[i] for i in ids))
        if 3*modulus>n//2:
            raise ArithmeticError("wrong exact weight after last digit")
        blocks = branches(n,E,t)
        if blocks is None:
            return Result("undecided", reason="all vertices have a three-residue edge")
        pending = False
        for ids in blocks:
            kept = [E[i] for i in ids]
            # Projection to a permutation can leave unused internal edges.
            good = [j for j,S in enumerate(edge_labels(n,kept)) if S]
            child, new_r = divide(n,[kept[j] for j in good],r)
            ans = visit(child,new_r,[original[ids[j]] for j in good],3*modulus)
            if ans.status=="YES":
                return ans
            pending |= ans.status=="undecided"
        return Result("undecided" if pending else "NO")

    ans = visit(edges,target,list(range(len(edges))),1)
    if ans.status=="YES":
        if (sum(edges[i][2] for i in ans.witness)!=target or
            sorted(v for i in ans.witness for v in edges[i][:2])!=list(range(n))):
            raise ArithmeticError("invalid exact witness")
    return ans
