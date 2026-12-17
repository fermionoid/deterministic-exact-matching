"""Independent brute force on induced vertex sets, plus assertions on Many.
Run from this directory with python3 -B and networkx. No file output.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random
from many_forbidden import Many, hub


class Exact:
    def __init__(self, n, E):
        self.n, self.E = n, tuple(E)
        self.full = (1 << n) - 1
        adj = [[] for _ in range(n)]
        for i, (a, b, w) in enumerate(E):
            adj[a].append((1 << b, w))
            adj[b].append((1 << a, w))

        @lru_cache(None)
        def enum(mask):
            if not mask:
                return frozenset([0])
            x = mask & -mask
            rem = mask ^ x
            ans = set()
            for y, w in adj[x.bit_length()-1]:
                if y & rem:
                    for cost in enum(rem ^ y):
                        ans.add(cost + w)
            return frozenset(ans)

        self.pm = enum
        if n % 2:
            self.rows = [enum(self.full ^ (1 << v)) for v in range(n)]
            self.D = {v for v, row in enumerate(self.rows) if row}
            covered = set(self.D)
            for u, v, _ in E:
                if u in self.D or v in self.D:
                    covered.update((u, v))
            self.ok = bool(self.D) and len(covered) == n

    def costs(self, V):
        return self.pm(sum(1 << i for i in V))

    def answer(self, L):
        return {s+e for i, row in enumerate(self.rows) for s in row for e in L[i]}

    def check(self, M, target, vertices):
        seen = set()
        value = 0
        for i in M:
            assert type(i) is int and 0 <= i < len(self.E)
            a, b, w = self.E[i]
            assert a not in seen and b not in seen and a != b
            seen.update((a, b))
            value += w
        assert value == target and seen == vertices, (self.E, M, value, target, seen, vertices)

    def witness(self, ans, L, target):
        h, e, M = ans
        assert h in self.D and e in L[h]
        self.check(M, target-e, set(range(self.n))-{h})


def expanded(S, k):
    order = sorted(S)
    ends = set(order[:k+1] + order[-k-1:])
    extra = {v for v in range(min(S), max(S)+1)
             if sum(z < v for z in S) > k and sum(z > v for z in S) > k}
    return ends, extra


class Monitor(Many):
    def __init__(self, oracle, stats):
        super().__init__(oracle.n, oracle.E)
        self.src = oracle
        self.stats = stats

    def parts(self, V):
        parts = super().parts(V)
        labels = {v:i for i,Q in enumerate(parts) for v in Q}
        assert set(labels) == V and sum(map(len,parts)) == len(V)
        for a,b,_ in self.E:
            if a in V and b in V:
                if self.src.costs(V-{a,b}):
                    assert labels[a] == labels[b]
                elif labels[a] == labels[b]:
                    self.stats['inert_internal_edges'] += 1
        for Q in parts:
            assert not (Q & self.bad) and self.src.costs(Q)
            C = {min(Q)}
            while True:
                old = len(C)
                for a,b,_ in self.E:
                    if a in Q and b in Q and (a in C or b in C) and self.src.costs(Q-{a,b}):
                        C.update((a,b))
                if old == len(C):
                    break
            assert C == Q
        return parts

    def tail(self, Q, k):
        tab = super().tail(Q,k)
        S = self.src.costs(Q)
        ends, extra = expanded(S,k)
        assert {v for v in tab if tab[v] is not None} == ends, (self.E,Q,k,tab,S)
        assert {v for v in tab if tab[v] is None} == extra, (self.E,Q,k,tab,S)
        for v in ends:
            self.src.check(tab[v],v,Q)
        self.stats['tables'] += 1
        self.stats['synthetic'] += len(extra)
        self.stats['synthetic_gap'] += len(extra-S)
        return tab

    def realize(self, parts, tables, choice, M, h, e):
        self.stats['sum_attempts'] += 1
        free = sum(T[z] is None for T,z in zip(tables,choice))
        self.stats['max_free'] = max(free,self.stats['max_free'])
        if free:
            self.stats['free_attempts'] += 1
            if free > 1:
                self.stats['multiple_free'] += 1
            sums = {0}
            for Q in parts:
                sums = {x+y for x in sums for y in self.src.costs(Q)}
            if sum(choice) not in sums:
                self.stats['branch_gap'] += 1
        t = sum(choice) + sum(self.E[i][2] for i in M) + e
        assert t in self.truth, (self.E,self.L,h,e,M,parts,choice,t,self.truth)
        result = super().realize(parts,tables,choice,M,h,e)
        self.src.witness(result,self.L,t)
        if result[0] != h:
            self.stats['changed_hole'] += 1
        if result[1] != e:
            self.stats['changed_cost'] += 1
        if not M <= set(result[2]):
            self.stats['changed_pins'] += 1
        return result

    def run(self,L,d,both=False):
        self.L = L
        self.truth = self.src.answer(L)
        for verbose in ([True,False] if both else [True]):
            self.count.clear()
            ans = self.solve(L,d,verify_all=verbose)
            assert set(ans)==self.truth,(self.E,L,d,ans,self.truth)
            for t,x in ans.items():
                self.src.witness(x,L,t)
            assert self.D == self.src.D
            assert self.bad == {h for h in self.src.D if d not in L[h]}
            self.stats.update(self.count)
            self.stats['queries'] += 1
            self.stats['witnesses'] += len(ans)
        return ans


def even(n,E,o,d,stats):
    oracle = Exact(n,E)
    target = oracle.pm(oracle.full)
    output = hub(n,E,o,d)
    assert set(output) == target,(n,E,o,d,target,output)
    for t,ids in output.items():
        oracle.check(ids,t,set(range(n)))
    stats['even'] += 1
    stats['even_witnesses'] += len(output)


def from_odd(src,L,d,rng,stats):
    n = src.n
    o = rng.randrange(n+1)
    idx = [v for v in range(n+1) if v != o]
    E = [(idx[u],idx[v],w) for u,v,w in src.E]
    for i,costs in enumerate(L):
        for c in costs:
            E.append((idx[i],o,c))
            if rng.random() < .24:
                E.append((o,idx[i],c))
    rng.shuffle(E)
    even(n+1,E,o,d,stats)


OPTS = [(),(0,),(1,),(0,1)]


def random_tests():
    rng = Random(241215)
    stats = Counter()
    for it in range(1250):
        n = rng.choice([1,3,5,7,9,11,13,15])
        order = list(range(n))
        rng.shuffle(order)
        E = [(a,b,rng.randrange(2)) for a,b in zip(order,order[1:])]
        density = rng.choice([0,.06,.14,.24,.41])
        for u,v in combinations(range(n),2):
            if rng.random() < density:
                E.append((u,v,rng.randrange(2)))
        for u,v,w in list(E):
            if rng.random() < .22:
                E.append((v,u,rng.randrange(2)))
        rng.shuffle(E)
        src = Exact(n,E)
        assert src.ok
        solver = Monitor(src,stats)
        target = rng.choice([0,1,2,3,n,rng.randrange(n+1)])
        bad = set(rng.sample(sorted(src.D),min(target,len(src.D))))
        d = rng.randrange(2)
        L = []
        for v in range(n):
            if v not in src.D:
                L.append(rng.choice(OPTS))
            elif v in bad:
                L.append(rng.choice([(),(1-d,)]))
            else:
                L.append(rng.choice([(d,),(0,1)]))
        solver.run(L,d,both=it%9==0)
        from_odd(src,L,d,rng,stats)
        if it%8==0:
            solver.run(L,1-d)
    print('random', dict(sorted(stats.items())),flush=True)


def orbits(n):
    pairs = list(combinations(range(n),2))
    maps = [[pairs.index(tuple(sorted([perm[u],perm[v]]))) for u,v in pairs]
            for perm in permutations(range(n))]
    seen = set()
    for word in product(range(3),repeat=len(pairs)):
        if word in seen:
            continue
        orbit = {tuple(word[i] for i in p) for p in maps}
        seen.update(orbit)
        yield [(a,b,w-1) for (a,b),w in zip(pairs,word) if w],len(orbit)
    assert len(seen) == 3**len(pairs)


def small():
    for n in [1,3,5]:
        stats = Counter()
        for E,size in orbits(n):
            stats['orbits'] += 1
            stats['labelled'] += size
            src = Exact(n,E)
            solver = Many(n,E)
            if not src.ok:
                if src.D:
                    try:
                        solver.solve([(0,)]*n,0)
                    except ValueError:
                        stats['outside'] += 1
                    else:
                        raise AssertionError((n,E,'coverage'))
                else:
                    assert solver.solve([(0,)]*n,0)=={}
                    stats['no_near'] += 1
                continue
            stats['valid_orbits'] += 1
            stats['valid_labelled'] += size
            D = sorted(src.D)
            for options in product(OPTS, repeat=len(D)):
                L = [()] * n
                for h,costs in zip(D,options):
                    L[h] = costs
                target = src.answer(L)
                for d in (0,1):
                    ans = solver.solve(L,d,verify_all=True)
                    assert set(ans)==target, (n,E,L,d,ans,target)
                    assert solver.D==src.D
                    for t,f in ans.items():
                        src.witness(f,L,t)
                    stats['queries'] += 1
                    stats['witnesses'] += len(ans)
            stats.update(solver.count)
        print('small',n,dict(sorted(stats.items())),flush=True)


if __name__ == '__main__':
    small()
    random_tests()
