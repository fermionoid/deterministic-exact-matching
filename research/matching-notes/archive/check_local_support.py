"""Integer tests for local_support.md. Python >= 3.9, no external packages."""
from itertools import permutations, product
from collections import deque


def sum_table(b):
    """Represent signed offsets t*A with bit positions shifted by t*M."""
    h = 2*b-3
    m = b*b-1
    q = (b-2)//12
    r = b-2+4*q
    assert h-6*q > r
    w = (1, b, 1-m, b-m)
    all_sums = [1]
    for t in range(1, h+1):
        v = 0
        for a in w:
            v |= all_sums[-1] << (m+a)
        assert not (v >> (t*m)) & 1
        all_sums.append(v)
        if t >= b:
            small = all_sums[t-(b-1)] << ((b-1)*m)
            assert small & v == small
    # At least one offset suffices, even after fixing damaged outer trees.
    for n in range(h-6*q, h+1):
        cover = 0
        for t in range(n-b+2, n+1):
            cover |= all_sums[t] << ((n-t)*m)
        for t in range(1, n+1):
            val = all_sums[t] << ((n-t)*m)
            assert val & cover == val
    return h


class Tree:
    def __init__(self, side):
        self.side = side
        self.tap = {}
        self.adj = []
        self.parts = [[], []]
        self.red = set()
        self.index = {}

    def path(self, side, n, prev=None, red=0):
        nodes = []
        last = prev
        for t in range(n):
            p = len(self.adj)
            self.adj.append(set())
            self.index[p] = len(self.parts[side])
            self.parts[side].append(p)
            if last is not None:
                self.adj[last].add(p)
                self.adj[p].add(last)
                if t % 2 == 0 and t < 2*red:
                    self.red.add((min(last,p), max(last,p)))
            nodes.append(p)
            side ^= 1
            last = p
        return nodes

    def check(self):
        assert len(self.parts[self.side]) == len(self.parts[1-self.side])+1
        assert len(set(self.tap.values())) == len(self.tap)
        assert all(t in self.parts[self.side] for t in self.tap.values())
        assert max(len(v)+(i in self.tap.values()) for i,v in enumerate(self.adj)) <= 3
        assert sum(map(len,self.adj)) == 2*(len(self.adj)-1)

    def local(self, tap):
        """Delete one outlet and force all other edges by stripping leaves."""
        gone = {tap}
        deg = [len(row) for row in self.adj]
        for v in self.adj[tap]:
            deg[v] -= 1
        leaves = deque(i for i,k in enumerate(deg) if k == 1 and i != tap)
        edges = []
        while leaves:
            u = leaves.popleft()
            if u in gone:
                continue
            assert deg[u] == 1
            v, = self.adj[u]-gone
            edges.append((u,v))
            gone.update([u,v])
            for a in (u,v):
                for t in self.adj[a]-gone:
                    deg[t] -= 1
                    if deg[t] == 1:
                        leaves.append(t)
        assert len(gone) == len(self.adj)
        return [(min(a,b),max(a,b)) for a,b in edges]


def trees(b):
    h = 2*b-3
    m = b*b-1
    labels = (0,1,b,1-m,b-m)
    row = Tree(0)
    outlets = row.path(0,9)[::2]
    for t,a in zip(outlets,labels):
        tail = row.path(1,2*(m+b)+1,t,red=m+a)[-1]
        for j,l in enumerate(row.path(0,2*h-1,tail)[::2]):
            row.tap[a,j] = l
    col = Tree(1)
    for p,u in zip(product(labels,range(h)),col.path(1,10*h-1)[::2]):
        col.tap[p] = u
    sols = []
    for tr in [row,col]:
        tr.check()
        cover = set()
        cur = {}
        for (a,j),u in tr.tap.items():
            ed = tr.local(u)
            assert len(tr.red.intersection(ed)) == (0 if tr.side else m+a)
            cover.update(ed)
            cur[a,j] = ed
        assert len(cover) == len(tr.adj)-1
        sols.append(cur)
    return h, labels, (row,col), sols


def sign_of_perm(seq):
    seen = set()
    sign = 1
    for j in range(len(seq)):
        if j in seen:
            continue
        v = j
        sign = -sign
        while v not in seen:
            seen.add(v)
            v = seq[v]
            sign = -sign
        assert v == j
    return sign


def sign_checks():
    h,labels,(row,col),(rr,cc) = trees(3)
    # Compare full permutation sign, and compare signs in all square subsets.
    def indices(tr):
        return {v:(side,i) for side in (0,1) for i,v in enumerate(tr.parts[side])}
    ir,ic = indices(row),indices(col)
    def edges(loc, idx):
        ans = {}
        for a,b in loc:
            if idx[a][0]:
                a,b=b,a
            assert idx[a][0]==0 and idx[b][0]==1
            ans[idx[a][1]]=idx[b][1]
        return ans
    x = {k:edges(v,ir) for k,v in rr.items()}
    y = {k:edges(v,ic) for k,v in cc.items()}
    def pm_sign(rows,cols,pi,tags):
        s = len(rows)
        rl,rs = map(len,row.parts)
        cl,cs = map(len,col.parts)
        p = [None]*(s*(rl+cl))
        for l,i in enumerate(rows):
            j=cols[pi[l]]
            a=tags[l]
            for u,v in x[a,j].items():
                p[rl*l+u]=rs*l+v
            for u,v in y[a,i].items():
                p[s*rl+cl*pi[l]+u]=s*rs+cs*pi[l]+v
            p[rl*l+ir[row.tap[a,j]][1]]=s*rs+cs*pi[l]+ic[col.tap[a,i]][1]
        return sign_of_perm(p)
    factor = {(i,j,a):pm_sign([i],[j],[0],[a])
              for i,j,a in product(range(h),range(h),labels)}
    from itertools import combinations
    count = 0
    for size in range(1,h+1):
        expected = None
        for I,J in product(combinations(range(h),size),repeat=2):
            for p in permutations(range(size)):
                for tags in product(labels,repeat=size):
                    s=pm_sign(I,J,p,tags)*sign_of_perm(p)
                    for u,i in enumerate(I):
                        s*=factor[i,J[p[u]],tags[u]]
                    if expected is None:
                        expected = s
                    assert s==expected
                    count+=1
    return count


if __name__ == '__main__':
    for B in range(14,64):
        sum_table(B)
    print('signed bitsets and damaged budgets B=14..63: ok')
    for B in (3,8,14,26):
        h, labels, (row,col), _ = trees(B)
        print('B',B,'trees',h,'per side, vertices',h*(len(row.adj)+len(col.adj)),
              'per-tree outlets',5*h,'all edges covered')
    print('full permutation signs in balanced subfamilies',sign_checks())
