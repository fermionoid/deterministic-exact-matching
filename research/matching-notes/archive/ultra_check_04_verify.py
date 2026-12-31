"""Exhaustive verification, all arithmetic over integers, no dependency on search."""
from functools import lru_cache
from itertools import product
E0 = [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(8,9,0),(10,11,0),(12,13,0),(14,15,0),(16,17,0),(18,19,0),(6,5,10),(4,3,-7),(2,1,-6),(0,7,2),(12,11,11),(10,0,-16),(1,9,-12),(8,13,16),(14,9,-18),(8,17,3),(16,3,11),(2,15,3),(10,15,4),(14,4,-20),(5,19,7),(18,11,8),(13,17,19),(16,7,-3),(6,19,17),(18,12,-34)]
def ids(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def reduce(rows,x):
    while x:
        i = x.bit_length()-1
        if i not in rows:
            break
        x ^= rows[i]
    return x

def basis(vecs):
    rows = {}
    for x in vecs:
        z = reduce(rows,x)
        if z:
            rows[z.bit_length()-1] = z
    return rows

def separator(vecs,z):
    rows = basis(vecs)
    z = reduce(rows,z)
    assert z
    p = z & -z
    for j in sorted(rows):
        if parity(p,rows[j]):
            p |= 1 << j
    return p

def parity(p, x):
    return bin(p & x).count("1") % 2


class Graph:
    def __init__(self,edges):
        self.ends = [(i,j) for i,j,w in edges]
        self.n = max(max(e) for e in self.ends)+1
        self.all = (1<<self.n)-1
        adj = [[] for _ in range(self.n)]
        for i,(u,v) in enumerate(self.ends):
            adj[u].append((v,i))
            adj[v].append((u,i))
        @lru_cache(None)
        def enum(vertices):
            if not vertices:
                return (0,)
            u = min(ids(vertices), key=lambda i:sum(vertices>>v&1 for v,e in adj[i]))
            rest = vertices ^ (1<<u)
            return tuple(m | (1<<i) for v,i in adj[u] if rest>>v&1
                         for m in enum(rest ^ (1<<v)))
        self.enum = enum
        self.pm = enum(self.all)
        self.pairs = []
        for e,(a,b) in enumerate(self.ends):
            for f,(u,v) in enumerate(self.ends):
                if e==f:
                    continue
                for x,y in ((u,v),(v,u)):
                    if a==x or b==y:
                        continue
                    self.pairs.append((e,f,self.all^(1<<a)^(1<<x),self.all^(1<<b)^(1<<y)))
        self.forces = {}
        for i in range(len(edges)):
            for j in range(i,len(edges)):
                mask = (1<<i)|(1<<j)
                choices=[x for x in self.pm if x&mask==mask]
                if choices:
                    self.forces[mask]=choices

    def run(self, weights, T=0, all_ties=False, verbose=True):
        @lru_cache(None)
        def val(x):
            return sum(weights[i] for i in ids(x))
        def best(values):
            if not values:
                return []
            v=min(values,key=lambda x:(val(x),x))
            return [x for x in values if val(x)==val(v)] if all_ties else [v]
        @lru_cache(None)
        def minor(r):
            return best(self.enum(r))
        x=best(self.pm)[0]
        target=val(x)+T
        first={m^x for choices in self.forces.values() for m in best(choices) if val(m)<=T}
        second=set()
        split=set()
        stats=[0]*4
        for e,f,r,s in self.pairs:
            stats[0]+=1
            for a,b in product(minor(r),minor(s)):
                stats[1]+=1
                H=val(a)+val(b)+weights[e]+weights[f]
                if H>target:
                    continue
                stats[2]+=1
                z=a^b^(1<<e)^(1<<f)
                # Common double edges cancel. The remaining graph is a union of cycles.
                todo=z
                cycles=[]
                while todo:
                    component=todo&-todo
                    endpoints=set(self.ends[component.bit_length()-1])
                    todo^=component
                    while True:
                        edge=next((j for j in ids(todo) if endpoints.intersection(self.ends[j])),None)
                        if edge is None:
                            break
                        endpoints.update(self.ends[edge])
                        component|=1<<edge
                        todo^=1<<edge
                    if bin(component).count('1')%2:
                        break
                    cycles.append(component)
                else:
                    second.add(z)
                    split.update(cycles)
                    stats[3]+=1
        msmall=[m for m in self.pm if val(m)<=T]
        full=basis(m^x for m in msmall)
        gen=basis(first|second)
        extra=basis(first|split|second)
        assert all(not reduce(full,z) for z in extra.values())
        missing=[m for m in msmall if reduce(gen,m^x)]
        if verbose:
            print('pm',len(self.pm),'cost <=T',len(msmall),'min',val(x),'X',list(ids(x)),'min tie count',sum(val(m)==val(x) for m in self.pm))
            print('all_ties',all_ties,'pair stats',stats,'distinct',len(first),len(second),'ranks I,II,U,U_split,V',len(basis(first)),len(basis(second)),len(gen),len(extra),len(full))
            print('missing',[(m,val(m),list(ids(m))) for m in missing])
            print('cost hist',sorted(val(m) for m in self.pm))
        p=None
        if missing:
            y=missing[0]
            p=separator(extra.values() if reduce(extra,x^y) else gen.values(),x^y)
            assert all(not parity(p,z) for z in first|second)
            assert parity(p,x^y)
            if verbose:
                print('label',list(ids(p)), 'pX',parity(p,x), 'pY',parity(p,y))
        return x, missing, gen, full, extra, p, stats

if __name__=='__main__':
    graph=Graph(E0)
    weights=[w for a,b,w in E0]
    strict=[((w+34)<<32)+(1<<i) for i,w in enumerate(weights)]
    for w,t,ties in [(weights,0,False),(weights,0,True),(strict,(340<<32)+1023,True)]:
        x,missing,u,v,split,p,stats=graph.run(w,t,ties)
        assert x==556140841 and missing==[1023]
        assert (len(u),len(v),len(split))==(9,10,9)
        assert not any(parity(77594625,z) for z in split.values())
        assert parity(77594625,x^1023)
        assert stats==([1620,1690,1112,614] if ties and t==0 else [1620,1620,1082,584])
