"""Independent determinant and symmetric completion checks. Standard library only."""
from collections import Counter, defaultdict
from itertools import permutations, combinations_with_replacement
from random import Random


def sign(perm):
    return (-1)**sum(x > y for j, y in enumerate(perm) for x in perm[:j])


def original(n):
    # det(W + D Z D^{-1}) as a formal polynomial. Z is symmetric, and
    # D has independent Laurent variables, W has independent ordered entries.
    table = defaultdict(Counter)
    for p in permutations(range(n)):
        for mask in range(1 << n):
            power = [0]*n
            w, z = [], []
            for i, j in enumerate(p):
                if mask >> i & 1:
                    power[i] += 1
                    power[j] -= 1
                    z.append((min(i,j), max(i,j)))
                else:
                    w.append((i,j))
            table[tuple(sorted(z))][tuple(w), tuple(power)] += sign(p)
    return table


def lifted(n, mon, shift, rng, stats):
    drop = {a for a,b in mon if a == b}
    core = [v for v in range(n) if v not in drop]
    if any(a != b and (a in drop or b in drop) for a,b in mon):
        return {}
    links = []
    nxt = n
    for h, (a, b) in enumerate(mon):
        if a == b:
            continue
        internal = 1 + (h+shift) % 3
        path = [a] + list(range(nxt,nxt+internal)) + [b]
        nxt += internal
        links.extend(zip(path,path[1:]))
    # Give every added vertex an arbitrary place in the order.
    order = core + list(range(n,nxt))
    rng.shuffle(order)
    ix = {x:j for j,x in enumerate(order)}
    marks = {frozenset(e) for e in links}
    assert len(marks) == len(links)
    occ = {}
    used = set()
    ans = Counter()

    def visit(h):
        if h == len(links):
            left = [x for x in order if x not in occ]
            right = [x for x in order if x not in used]
            for more in permutations(right):
                perm = {**occ, **dict(zip(left, more))}
                # Every permutation on the enlarged complete matrix touching
                # all required pairs is generated, including double use.
                if any(frozenset(e) in marks for e in zip(left, more)):
                    continue
                assert len(occ) == len(links)
                assert all(a < n and b < n for a,b in zip(left,more))
                stats['expanded_perms'] += 1
                power = [0]*nxt
                for x,y in occ.items():
                    power[x] += 1
                    power[y] -= 1
                assert not any(power[n:])
                sig = sign([ix[perm[x]] for x in order])
                ans[tuple(sorted(zip(left,more))), tuple(power[:n])] += sig
            return
        a, b = links[h]
        for assignment in [((a,b),), ((b,a),), ((a,b),(b,a))]:
            if any(x in occ or y in used for x,y in assignment):
                continue
            for x,y in assignment:
                occ[x] = y
                used.add(y)
            visit(h+1)
            for x,y in assignment:
                del occ[x]
                used.remove(y)
    visit(0)
    return {key: val * (-1)**(nxt-n) for key,val in ans.items() if val}


def check_coefficients(rng):
    stats = Counter()
    for n in range(1,5):
        tab = original(n)
        entries = list(combinations_with_replacement(range(n),2))
        for d in range(n+1):
            for mon in combinations_with_replacement(entries,d):
                counts = Counter(mon)
                if any(c > (1 if a==b else 2) for (a,b),c in counts.items()):
                    continue
                stats['monomials'] += 1
                rep = sum(c == 2 for c in counts.values())
                tgt = {k:v*(2**rep) for k,v in tab[mon].items() if v}
                stats['nonzero'] += bool(tgt)
                stats['nonzero_repeat'] += bool(tgt) and rep > 0
                for offset in range(3):
                    got = lifted(n,mon,offset,rng,stats)
                    assert tgt == got, (n,mon,offset,tgt,got)
    print("symbolic", dict(stats))


def elim(mat, p):
    a = [list(row) for row in mat]
    pivots = []
    r = 0
    if not a:
        return pivots,a
    for j in range(len(a[0])):
        pivot = next((i for i in range(r,len(a)) if a[i][j] % p), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        t = pow(a[r][j], -1, p)
        a[r] = [(t*x)%p for x in a[r]]
        for i, row in enumerate(a):
            if i != r and row[j] % p:
                a[i] = [(x-row[j]*y)%p for x,y in zip(row,a[r])]
        pivots.append(j)
        r += 1
    return pivots,a


def rank(a,p):
    return len(elim(a,p)[0])


def transpose(a):
    return list(zip(*a))


def sub(a,b,p):
    return [[(x-y)%p for x,y in zip(u,v)] for u,v in zip(a,b)]


def dot(x,y,p):
    return sum(a*b for a,b in zip(x,y)) % p


def mv(a,x,p):
    return [dot(row,x,p) for row in a]


def mm(a,b,p):
    return transpose([mv(a,x,p) for x in transpose(b)])


def null_basis(a,n,p):
    piv, r = elim(a,p)
    for j in range(n):
        if j not in piv:
            v = [int(k == j) for k in range(n)]
            for i,c in enumerate(piv):
                v[c] = -r[i][j] % p
            yield v


def trial(q,p,n,rng,stats):
    def randmat():
        return [[rng.randrange(p) for _ in range(n)] for _ in range(n)]

    b0 = randmat()
    mats, cols, col_img, row_img = [], [], [], []
    for j in range(q-1):
        while True:
            a = randmat()
            # Some trials allow ranks strictly less than n.
            c = sub(b0,a,p)
            r = sub(transpose(b0),a,p)
            t = min(rank(c,p),rank(r,p))
            if t > 2*q:
                stats['deficient'] += t < n
                break
        words = [[(x-y)%p for x,y in zip(mv(transpose(a),v,p), mv(b,v,p))]
                 for b,v in zip(mats,cols)]
        options = list(null_basis(words,n,p))
        assert len(options) >= n-j
        for attempt in range(100):
            v = mv(transpose(options),[rng.randrange(p) for _ in options],p)
            h,g = mv(c,v,p), mv(r,v,p)
            if all(rank(u+[z],p) == j+1 for u,z in
                   [(cols,v),(col_img,h),(row_img,g)]):
                break
        else:
            raise AssertionError((p,q,'basis selection'))
        mats.append(a)
        cols.append(v)
        col_img.append(h)
        row_img.append(g)
    # rows of this matrix are the transposes of the new basis vectors
    rows = cols[:]
    for i in range(n):
        e = [int(j == i) for j in range(n)]
        if rank(rows+[e],p) > len(rows):
            rows.append(e)
    assert len(rows) == n
    t = q-1
    fixed = [mv(rows,mv(b,v,p),p) for b,v in zip(mats,cols)]
    assert all(fixed[i][j] == fixed[j][i] for i in range(t) for j in range(t))
    trans = [mm(mm(rows,b,p),transpose(rows),p) for b in [b0]+mats]
    for _ in range(200):
        z = randmat()
        for i in range(n):
            for j in range(i,n):
                z[i][j] = z[j][i] = fixed[i][j] if i < t else z[i][j]
        # z is the negative of the proposed symmetric perturbation
        if rank(sub(trans[0],z,p),p) == n:
            assert all(rank(sub(a,z,p),p) < n for a in trans[1:])
            stats['symmetric_witnesses'] += 1
            return
    raise AssertionError((q,p,'completion'))


if __name__ == "__main__":
    rng = Random(288)
    check_coefficients(rng)
    for q,p in [(3,5),(5,3),(3,7),(5,7)]:
        stats = Counter()
        for rep in range(40):
            trial(q,p,2*q+1+(rep%3),rng,stats)
        print("phase count, characteristic",q,p,dict(stats))
