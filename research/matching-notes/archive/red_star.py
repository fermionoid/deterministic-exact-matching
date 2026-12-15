"""Stronger parsimonious reduction: remove one vertex and the maximum
degree is three, the red components are all P2 or P3. No third-party code.
"""
from dataclasses import dataclass

from red_tree import _check


@dataclass(frozen=True)
class Star:
    original_n: int
    original: tuple
    n: int
    edges: tuple
    m: int
    path_edges: tuple
    choices: dict

    def target(self,r):
        N = self.original_n//2
        return self.m*((N+2)*N+r)

    def lift(self, matching):
        ids,r = _check(self.original_n,self.original,matching)
        chosen = [0,1,2]
        red = set()
        for i in ids:
            u,v,_ = self.original[i]
            red.update(self.choices[u,i])
            red.update(self.choices[v,i])
            red.update(self.path_edges[i][::2])
        # Add all red edges of the second (paired) paths.
        for path in self.path_edges[len(self.original):]:
            red.update(path[1::2])
        covered = {v for i in red for v in self.edges[i][:2]}
        chosen.extend(red)
        for i,(a,b,c) in enumerate(self.edges):
            if i>2 and c==0 and a not in covered and b not in covered:
                chosen.append(i)
        chosen,w = _check(self.n,self.edges,chosen)
        assert w==self.target(r)
        return chosen

    def project(self, matching, r):
        ids,w = _check(self.n,self.edges,matching)
        if not 0<=r<=self.original_n//2 or w!=self.target(r):
            raise ValueError("wrong target")
        used = set(ids)
        original = tuple(i for i,p in enumerate(self.path_edges[:len(self.original)])
                         if p and p[0] in used)
        assert self.lift(original)==ids
        return original


def build(n, edges):
    edges = tuple(edges)
    if not isinstance(n,int) or n<=0 or n%2:
        raise ValueError("need a positive even order")
    items = [[] for _ in range(n)]
    for i,(a,b,c) in enumerate(edges):
        if not (isinstance(a,int) and isinstance(b,int) and 0<=a<n and 0<=b<n
                and isinstance(c,int) and c in (0,1)):
            raise ValueError("invalid input")
        if a!=b:
            items[a].append(i)
            items[b].append(i)
    if not all(items):
        raise ValueError("isolated vertex")
    H = 1+(max([n]+list(map(len,items)))-1).bit_length()
    M = 2*H+10
    D = H+2
    K = M*(n//2)
    p,q,s,t,u,z = range(n,n+6)
    out = [(p,u,0),(s,z,0),(t,q,0),(p,s,1),(s,t,1),(t,u,1),(p,q,1),(q,z,1)]
    out.extend((p,i,1) for i in range(n))
    pot = [0]*(n+6)

    def fresh(value):
        pot.append(value%M)
        return len(pot)-1

    def selectors(root,options):
        last = {}
        # Binary prefix tree. Each new child uses red then blue.
        for j,opt in enumerate(options):
            a = root
            prefix = []
            for i in range(1,H+1):
                key = (i,j>>(H-i))
                if key not in last:
                    l,v = fresh(i),fresh(-i)
                    last[key] = v,len(out)
                    out.extend([(a,l,1),(l,v,0),(p,v,1)])
                a,e = last[key]
                prefix.append(e)
            yield opt,a,tuple(prefix)

    for v,a,_ in selectors(q,range(n)):
        leaf,tail = fresh(0),fresh(0)
        out.extend([(a,leaf,1),(leaf,tail,0),(tail,v,1)])
    ports,choices = {},{}
    for v in range(n):
        for i,a,prefix in selectors(v,items[v]):
            ports[v,i] = a
            choices[v,i] = prefix

    def path(a,b,length,start):
        ids = []
        for j in range(length):
            c = start ^ (j&1)
            s = (c-pot[a])%M
            dest = fresh(s) if j+1<length else b
            assert pot[dest]==s
            ids.append(len(out))
            out.append((a,dest,c))
            if c and 0<j<length-1:
                # Fix the four ports used by the edge-coverage proof.
                i = j//2
                L = (length+1)//2
                if start and i in (1,L-3):
                    v = a
                elif start and i in (2,L-2):
                    v = dest
                else:
                    v = a if pot[a]!=D+2 else dest
                assert pot[v]!=D+2
                out.append((p,v,1))
            a = dest
        return tuple(ids)

    paths = []
    for i,(a,b,c) in enumerate(edges):
        L = M*(2+c)-2*H
        paths.append(path(ports[a,i],ports[b,i],2*L-1,1) if a!=b else ())
    paths.extend(path(v,v+1,2*K+1,0) for v in range(0,n,2))
    return Star(n,edges,len(pot),tuple(out),M,tuple(paths),choices)


def _matchings(n,edges):
    adj = [[] for _ in range(n)]
    nbr = [0]*n
    for i,(u,v,_) in enumerate(edges):
        if u!=v:
            for a,b in ((u,v),(v,u)):
                adj[a].append((b,i))
                nbr[a] |= 1<<b
    # At a branch, only neighbours of the two covered vertices can
    # newly become forced. This search uses no information about colours.
    stack = [((1<<n)-1,(),(1<<n)-1)]
    while stack:
        free,ids,dirty = stack.pop()
        while free:
            while dirty:
                u = (dirty & -dirty).bit_length()-1
                dirty ^= 1<<u
                a = nbr[u]&free
                if not a & (a-1):
                    break
            else:
                u = (free & -free).bit_length()-1
            choices = [(v,i) for v,i in adj[u] if free>>v&1]
            if not choices:
                break
            for v,i in choices[1:]:
                rest = free ^ (1<<u) ^ (1<<v)
                stack.append((rest,ids+(i,),rest & (dirty|nbr[u]|nbr[v])))
            v,i = choices[0]
            free ^= (1<<u) ^ (1<<v)
            dirty = free & (dirty|nbr[u]|nbr[v])
            ids += (i,)
        if not free:
            yield tuple(sorted(ids))


def check(n,edges):
    from red_tree import _structure
    tree = build(n,edges)
    _structure(tree)
    red = [[] for _ in range(tree.n)]
    degree = [0]*tree.n
    for a,b,c in tree.edges:
        if n in (a,b):
            continue
        degree[a] += 1
        degree[b] += 1
        if c:
            red[a].append(b)
            red[b].append(a)
    assert max(degree)<=3
    seen = {n}
    for v in range(tree.n):
        if v in seen:
            continue
        queue = [v]
        seen.add(v)
        for u in queue:
            for w in red[u]:
                if w not in seen:
                    queue.append(w)
                    seen.add(w)
        assert 2<=len(queue)<=3
    original = set(_matchings(n,edges))
    mapping = {tree.lift(ids):ids for ids in original}
    targets = {tree.target(r):r for r in range(n//2+1)}
    covered = set()
    count = 0
    for ids in _matchings(tree.n,tree.edges):
        count += 1
        covered.update(ids)
        w = sum(tree.edges[i][2] for i in ids)
        if w in targets:
            assert mapping.pop(ids)==tree.project(ids,targets[w])
    assert not mapping and len(covered)==len(tree.edges)
    return tree.n,count,len(original)


if __name__=="__main__":
    from itertools import combinations
    from random import Random
    rng = Random(367)
    cases = [(2,[(0,1,c)]) for c in (0,1)]
    cases.append((2,[(0,0,1),(0,1,0),(1,0,1),(0,1,1)]))
    cases.extend([(4,[(0,1,1),(0,2,0),(0,3,1)]),
                  (4,[(i,j,(i+j)%2) for i,j in combinations(range(4),2)])])
    for n in (4,6):
        for _ in range(4):
            cases.append((n,[(u,u+1,rng.randrange(2)) for u in range(0,n,2)]+[
                (rng.randrange(n),rng.randrange(n),rng.randrange(2)) for _ in range(3)]))
    total = lifted = targets = 0
    for n,edges in cases:
        size,k,v = check(n,edges)
        print(n,len(edges),size,k,v)
        total += k
        lifted += v
        targets += n//2+1
    print(len(cases),"graphs",targets,"targets",total,"output matchings",lifted,"lifts")
