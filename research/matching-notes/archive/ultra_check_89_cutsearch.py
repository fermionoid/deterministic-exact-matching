"""Round 89. All pairs of original vertices are available as demands.
Endpoints may coincide across demands (or use private leaves).
Search over demand lists on each graph via exact hitting and Menger constraints.
"""
import itertools as it
import random
import argparse


def cuts(n, adj, size):
    # B[a*n+b] is the list, as a bit mask, of size-size cuts killing all a->b paths.
    B = [0]*(n*n)
    choices = list(it.combinations(range(n), size))
    for j, cut in enumerate(choices):
        keep = ((1<<n)-1) ^ sum(1<<i for i in cut)
        reach = [(a | (1 << i)) & keep if (keep >> i) & 1 else 0
                 for i, a in enumerate(adj)]
        for h in range(n):
            for i, w in enumerate(reach):
                if w & (1 << h):
                    reach[i] |= reach[h]
        for i, w in enumerate(reach):
            for z in range(n):
                if not w & (1 << z):
                    B[i*n+z] |= 1 << j
    return B, choices


def bits(mask):
    while mask:
        z = mask & -mask
        yield z.bit_length()-1
        mask ^= z


def find(n, adj, k, score, include_diag=True, cap=0):
    live, _ = cuts(n, adj, 0)
    b, _ = cuts(n, adj, k-1)
    c, slots = cuts(n, adj, score-1)
    alive = (1 << len(slots))-1
    pairs = [p for p in range(n*n) if not live[p] and (include_diag or p//n != p % n)]
    pairs.sort(key=lambda p:c[p].bit_count())
    if not pairs:
        return None
    cover = [sum(1<<i for i, p in enumerate(pairs) if not c[p] >> j & 1)
             for j in range(len(slots))]
    if min(cover)==0:
        return None
    # A k-set fails exactly if a cut separates all k^2 ordered pairs.
    # With k==3, precompute four ordered-pair constraints for every pair.
    if k == 3:
        joint = [[b[p] & b[q] & b[(p//n)*n+q%n] & b[(q//n)*n+p%n]
                  for q in pairs] for p in pairs]
    memo = {}
    def compatible(indices):
        if k == 3:
            i,j,h = indices
            return joint[i][j] & joint[i][h] & joint[j][h]
        mask = b[pairs[indices[0]]]
        for i in indices:
            for j in indices:
                mask &= b[(pairs[i]//n)*n+pairs[j]%n]
        return mask

    def allowed(tup):
        if tup not in memo:
            memo[tup] = sum(1<<i for i in range(len(pairs)) if compatible(tup+(i,)))
        return memo[tup]

    visits = 0
    def branch(kept, options, left):
        nonlocal visits
        if not left:
            return [divmod(pairs[i],n) for i in kept]
        visits += 1
        if cap and visits>cap:
            raise TimeoutError
        # Some available demand must be live outside this putative hitting set.
        trials = min((cover[h]&options for h in bits(left)),key=int.bit_count)
        for i in bits(trials):
            options ^= 1<<i
            good = options
            for tup in it.combinations(kept, k-2):
                good &= allowed(tuple(sorted(tup+(i,))))
            answer = branch(kept+(i,),good,left & c[pairs[i]])
            if answer:
                return answer
        return None

    return branch((),(1<<len(pairs))-1,alive)


def graphs(n, exhaustive, loops, seed):
    if exhaustive:
        arcs = [(u,v) for u in range(n) for v in range(n) if u != v]
        for mask in range(1 << len(arcs)):
            adj = [0]*n
            for h in bits(mask):
                u,v=arcs[h]
                adj[u] |= 1 << v
            yield adj
        return
    rng=random.Random(seed)
    for _ in range(loops):
        p = rng.uniform(0.1,0.8)
        kind = rng.randrange(4)
        adj=[0]*n
        if kind==0:
            for u in range(n):
                adj[u] |= 1 << ((u+1)%n)
        for u,v in it.combinations(range(n),2):
            if kind == 1:
                if rng.random() < p:
                    if rng.getrandbits(1):
                        adj[u] |= 1<<v
                    else:
                        adj[v] |= 1<<u
            else:
                if rng.random() < p:
                    adj[u] |= 1<<v
                if kind!=2 and rng.random() < p:
                    adj[v] |= 1<<u
        yield adj


if __name__=='__main__':
    pa=argparse.ArgumentParser()
    pa.add_argument("n",type=int)
    pa.add_argument("k",type=int)
    pa.add_argument("score",type=int)
    pa.add_argument("--all",action="store_true")
    pa.add_argument("--loops",type=int, default=100)
    pa.add_argument("--seed",type=int,default=890023)
    pa.add_argument("--cap",type=int,default=0)
    pa.add_argument("--no-diag",action='store_true')
    args=pa.parse_args()
    skipped=0
    for cnt, adj in enumerate(graphs(args.n,args.all,args.loops,args.seed),1):
        try:
            ans = find(args.n,adj,args.k,args.score,not args.no_diag,args.cap)
        except TimeoutError:
            skipped += 1
            continue
        if ans:
            print("example",cnt,adj,ans)
            break
    else:
        print("no example",cnt-skipped,"graphs completed",skipped,"skipped")

