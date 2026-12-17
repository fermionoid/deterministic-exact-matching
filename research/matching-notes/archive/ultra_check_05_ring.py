"""A ring of Petersen subgraphs. No imported matching library."""
from itertools import combinations
from ultra_check_05_ports import E, matchings, lift


def make(k):
    assert k>=4
    m=4*k
    blocks=[(j,(j+1)%k,k+3*j,k+3*j+1,k+3*j+2) for j in range(k)]
    edges=[(i,m+i) for i in range(m)]
    idx=[]
    for row in blocks:
        idx.append(list(row)+list(range(len(edges),len(edges)+10)))
        for a,b in E[5:]:
            edges.append((row[a%5]+(a//5)*m,row[b%5]+(b//5)*m))
    colors=[int(i>=m and (i-m)%10<5) for i in range(len(edges))]
    assert len(edges)==14*k and len({tuple(sorted(e)) for e in edges})==len(edges)
    return m,blocks,idx,edges,colors


def verify(k):
    m,blocks,idx,edges,p=make(k)
    x=set(range(m))
    def weight(pm):
        return sum(p[i] for i in pm)
    def real(pm):
        assert sorted(v for e in pm for v in edges[e])==list(range(2*m))
        return weight(pm)
    assert real(x)==0
    # The red edges determine which sites need to be matched on the blue layer.
    red=[e for e in range(len(edges)) if p[e]]
    blue=[(a-m,b-m,i) for i,(a,b) in enumerate(edges) if a>=m]
    def complete(left):
        if not left:
            return True
        a=min(left)
        return any(complete(left-{a,b^c^a}) for b,c,i in blue if a in (b,c) and b in left and c in left)
    goal=k if k%2 else k+1
    for t in range(1,goal,2):
        total=0
        for choose in combinations(red,t):
            sites={v for e in choose for v in edges[e]}
            if len(sites)<2*t:
                continue
            total+=1
            assert not complete(sites),(k,t,choose)
        print('k,odd cost,disjoint red choices checked',k,t,total)
    # 0-4-1 in each block, or 0-4-2-3-1 in the first when k is even.
    tour=set()
    for j,row in enumerate(idx):
        tour.update(row[u] for u in ([9,12,7,11] if not j and k%2==0 else [9,14]))
    used={a%m for e in tour for a in edges[e]}
    y=tour|(x-used)
    assert real(y)==goal
    print('n,m,min odd,witness edge IDs',2*m,len(edges),goal,sorted(y))
    # Construct cheap ordinary matchings and integer projections in individual blocks.
    covered=set(x)
    examples=[]
    for row in idx:
        unchanged=x-set(row[:5])
        for i in range(5):
            subset={i,5+(i+1)%5,5+(i+3)%5,10+(i+1)%5,10+(i+2)%5}
            local={row[e] for e in subset}
            assert real(local|unchanged)==2
            covered.update(local)
            h=(set(row)-local)
            assert weight(h)==3
            examples.append((h,unchanged))
    assert covered==set(range(len(edges)))
    # Directly verify each requested endpoint/phase pin. In the untouched part
    # both copies of each unchanged blue spoke are forced.
    hits=0
    for v in range(2*m):
        for b in (0,1):
            arcs=lift(2*m,edges,p,v,b)
            for i,ends in enumerate(edges):
                if v not in ends:
                    continue
                for h,other in examples:
                    if i not in h:
                        continue
                    allowed=[z for z in arcs if z[2] in h or z[2] in other]
                    need=sorted(list(h)+list(other)*2)
                    if any(sorted(pm)==need for pm in matchings(4*m,allowed)):
                        hits+=1
                        break
                else:
                    raise AssertionError((v,b,i))
    assert hits==4*len(edges)
    for s in x:
        seen={min(x-{s})}
        for j in range(k):
            for block in blocks:
                if seen.intersection(block):
                    seen|=set(block)-{s}
        assert seen==x-{s}
    print('covered original edges,all pins verified,deleted-site checks',len(covered),hits,m)


if __name__=='__main__':
    verify(4)
    verify(5)
