"""Round 95. Verify a family with a unique barrier and a forced neutral revisit.
No dependencies beyond the Python standard library.  Use Python with asserts.
"""
from functools import lru_cache
from itertools import combinations

def construct(m):
    # Matched vertices have indices 2e and 2e+1.
    graph = []
    def edge(a, b):
        assert a != b
        graph[a].add(b)
        graph[b].add(a)
    def pair():
        u = len(graph)
        graph.extend([set(), set()])
        edge(u, u+1)
        return (u, u+1)
    W = [pair() for _ in range(m+1)]
    blocks = []
    path = list(W[0])
    for i in range(m):
        a = [pair() for _ in range(4)]
        x, y, t, d, e = pair(), pair(), pair(), pair(), pair()
        ports = x + y + (d[1],e[0])
        for u, v in combinations(ports, 2):
            edge(u, v)
        for u in ports:
            for v in W[i] + W[i+1] + sum(a, ()) + t + (d[0],e[1]):
                edge(u, v)
        for v in t:
            edge(W[i][1], v)
        P = a[0]+x+a[1][::-1]
        R = a[2]+y+a[3][::-1]
        path.extend(x+d+t+e+y+W[i+1])
        blocks.append((P, R, ports, t))
    return graph, W, blocks, tuple(path)

def components(graph, omit):
    vertices = set(range(len(graph)))-omit
    parts = []
    while vertices:
        stack = [vertices.pop()]
        for v in stack:
            for u in graph[v]&vertices:
                vertices.remove(u)
                stack.append(u)
        parts.append(set(stack))
    return parts

def alternating(graph, p):
    assert len(p)%2 == 0 and len(set(p)) == len(p)
    for i, (u, v) in enumerate(zip(p, p[1:])):
        assert u in graph[v] and ((u^1 == v) == (i%2 == 0))

def triangle_certificate(graph, part, root):
    # Starting with root, add pairs attached by both ends to one old vertex.
    # An old exposed vertex survives; to expose one new vertex, use the
    # other to cover the common neighbour exposed in the older graph.
    assert root in part and (root^1) not in part
    grown = {root}
    order = [root]
    for u in order:
        for v in graph[u]:
            if v in part and v not in grown and (v^1) in graph[u]:
                assert (v^1) in part-grown
                grown.update([v, v^1])
                order.extend((v, v^1))
    assert grown == part

def exact(graph, terminals, ports):
    # Independent subset matching and barrier enumeration on the first size.
    @lru_cache(None)
    def pm(rest):
        if not rest: return True
        u = min(rest)
        return any(pm(rest-{u,v}) for v in graph[u]&rest)
    whole = frozenset(range(len(graph)))
    for k in (0,2,4,6):
        for gone in combinations(terminals, k):
            assert pm(whole-set(gone)) == (k<6)
    rem = whole-set(terminals)
    tight = []
    for k in range(len(rem)+1):
        for S in combinations(rem, k):
            parts = components(graph, set(S)|set(terminals))
            if sum(len(c)%2 for c in parts)>k:
                tight.append(set(S))
    assert tight == [set(ports)]
    return len(tight)

def run(m):
    graph, W, blocks, Q = construct(m)
    alternating(graph, Q)
    allA = set()
    for i,(P,R,ports,t) in enumerate(blocks):
        alternating(graph, P)
        alternating(graph, R)
        assert not set(P)&set(R) and not allA.intersection(P+R)
        allA.update(P+R)
        T = (P[0],P[-1],R[0],R[-1],Q[0],Q[-1])
        assert len(set(T)) == 6
        assert all(not {u,u^1}.intersection({v,v^1}) for u,v in combinations(T,2))
        assert not set(Q)&{P[0],P[-1],R[0],R[-1]}
        assert not set(P+R)&{Q[0],Q[-1]}
        for j,(_,_,other,_) in enumerate(blocks):
            if j != i:
                assert not set(P+R)&set(other)
        B = set(T+ports)
        parts = components(graph, B)
        assert len(parts)==8
        L, = [c for c in parts if Q[1] in c]
        Rpart, = [c for c in parts if Q[-2] in c]
        assert L is not Rpart
        for r in T+ports[4:]:
            c, = [c for c in parts if (r^1) in c]
            assert (r^1) in c and {u for u in c if (u^1) in B}=={r^1}
            triangle_certificate(graph, c, r^1)
            assert all(graph[v]&c for v in ports)
        # A clique of six ports reaches each of eight odd factor-critical
        # components.  Every nonport can be exposed.  All six ports
        # are necessary in any Tutte witness, see the accompanying proof.
        assert set(ports[:4])=={u for u in B if (u^1) in B}
        for k in range(7):
            for S in combinations(ports,k):
                w = sum(len(c)%2 for c in components(graph,set(T+S)))-k
                assert (w>0)==(k==6)
        pos = Q.index(ports[0])
        d,e = ports[4:]
        assert Q[pos:pos+10] == ports[:2]+(d^1,d)+t+(e,e^1)+ports[2:4]
        assert {d^1} in parts and {e^1} in parts
        assert set(Q[1:pos])<=L and set(t)<=L and set(Q[pos+10:-1])<=Rpart
        # Each of the three two-request choices has explicit disjoint routes.
        for A,through in ((P,ports[2:4]), (R,ports[:2])):
            altQ = Q[:pos]+through+Q[pos+10:]
            alternating(graph,altQ)
            assert set(altQ).isdisjoint(A)
        if m==1:
            print("direct PM tests 32 / all 65536 subsets, witnesses", exact(graph,T,ports))
    print("m, |V|, |E|, |Q|_F, max A load, max Q load",m,len(graph),
          sum(map(len,graph))//2,len(Q)//2,"1/"+str(m),1)

if __name__ == "__main__":
    for m in (1, 2, 5, 11, 101):
        run(m)

