"""Exact finite certificates for common_projection.md. Python 3 standard library.
Use integer counts throughout. No LP solver, no tolerance, no other project modules.
"""
from collections import Counter, defaultdict
from itertools import combinations
import sys


class Instance:
    def __init__(self,k,ring):
        assert (k>=30 and k%4==2) if ring else k==7
        self.k,self.ring=k,ring
        self.n=8*k
        self.X=set(range(4*k))
        self.edges=[(2*i,2*i+1) for i in range(4*k)]
        self.p=[0]*(4*k)
        self.joints=[]
        self.starts=range(k) if ring else range(1)

        def corner(vertices,bit,only_cross=False):
            for a,b in combinations(sorted(vertices),2):
                if only_cross and a//8==b//8:
                    continue
                self.edges.append((a,b))
                self.p.append(bit)

        for j in range(k if ring else k+1):
            left=[8*((j-1)%k)+t for t in (1,2)] if ring or j>0 else []
            right=[8*j+t for t in (7,0)] if j<k else []
            self.joints.append((left,right))
            corner(left+right,j%2,not ring and len(left+right)==4)
        for j in range(k):
            corner([8*j+3,8*j+4],j%2)
            corner([8*j+5,8*j+6],1-j%2)
        self.lookup={ends:i for i,ends in enumerate(self.edges)}
        assert len(self.lookup)==len(self.edges)==(12*k if ring else 68)
        assert all(a<b for a,b in self.edges)
        self.non=set(range(len(self.edges)))-self.X
        self.blocks={e:{v//8 for v in self.edges[e]} for e in self.non}
        self.segments={s:[(s+j)%k for j in range(7)] for s in self.starts}
        self.atoms={}
        for s in self.starts:
            for bits in range(64):
                y=tuple(sorted(self.build(s,bits)))
                assert self.is_pm(y) and self.fee(y)==14
                assert len(self.non.intersection(y))==28
                self.atoms[s,bits]=y
        assert len(set(self.atoms.values()))==len(self.atoms)

    def eid(self,a,b):
        return self.lookup[min(a,b),max(a,b)]

    def fee(self,h):
        return sum(self.p[i] for i in h)

    def is_pm(self,m):
        return sorted(v for i in m for v in self.edges[i])==list(range(self.n))

    def build(self,s,bits,hole=None,route=None):
        # hole is the *position* 1..5 of the exceptional square in the chosen segment.
        seg=self.segments[s]
        out=[i for i in self.X if i//4 not in seg]
        H=out if hole is None else out*2
        a=self.joints[s][1]
        b=self.joints[(seg[-1]+1)%self.k if self.ring else 7][0]
        H.extend([self.eid(*a),self.eid(*b)])
        for i,j in enumerate(seg):
            if hole is not None and i!=hole:
                H.extend(range(4*j,4*j+4))
            if i==hole:
                # route 0 doubles the direct side, route 1 doubles the other three.
                unused=(1,2,3) if route==0 else (0,)
                for r in unused:
                    H.extend([4*j+r]*2)
            for d in (3,5):
                edge=self.eid(8*j+d,8*j+d+1)
                H.extend([edge]*(1 if i!=hole else 2*route))
            if not i:
                continue
            left,right=self.joints[j]
            if i==hole:
                H.extend(self.eid(x,right[1-route]) for x in left)
            elif i-1==hole:
                H.extend(self.eid(left[route],x) for x in right)
            else:
                bit=(bits>>(i-1))&1
                H.extend(self.eid(x,right[r^bit]) for r,x in enumerate(left))
        return H

    def verify_lift(self,H,v,b):
        # Work with actual occurrence IDs, including parallel copies of the same edge.
        # Traverse each component and assign an explicit pair of ports to every edge.
        adj=[[] for _ in range(self.n)]
        for pos,i in enumerate(H):
            a,u=self.edges[i]
            adj[a].append((pos,u))
            adj[u].append((pos,a))
        assert len(H)==self.n and all(len(row)==2 for row in adj)
        used=bytearray(2*self.n)
        odd=[]
        for root in [v]+list(range(self.n)):
            if used[2*root]:
                continue
            u=root
            outport=0
            prev=-1
            length=0
            while True:
                pos,w=adj[u][0] if adj[u][0][0]!=prev else adj[u][1]
                val=self.p[H[pos]]^b
                su=0 if u==v else outport
                sw=val^su
                incoming=1 if w==root else sw
                assert su^(0 if w==v else incoming)==val
                ii=2*u+outport
                jj=2*w+incoming
                assert not used[ii] and not used[jj]
                used[ii]=used[jj]=1
                length+=1
                if w==root:
                    break
                u,prev,outport=w,pos,1-incoming
            if length%2:
                odd.append(length)
        assert all(used) and len(odd)==2
        return tuple(sorted(odd))

    def verify(self):
        atoms=self.atoms
        n_atoms=len(atoms)
        Z=Counter(i for m in atoms.values() for i in m)
        assert all(Z[e]>0 for e in self.non)
        assert sum(Z[e] for e in self.non)==28*n_atoms
        assert sum(self.p[i]*v for i,v in Z.items())==14*n_atoms
        rows=defaultdict(Counter)
        for m in atoms.values():
            for e in self.non.intersection(m):
                rows[e].update(m)
        count=0
        pairs=0
        hist=Counter()
        costs=Counter()
        for e in sorted(self.non):
            assert rows[e][e]==Z[e]
            assert all(rows[e][f]==rows[f][e] for f in self.non)
            # Check the unnormalised residual using the actual complementary list.
            residual=Counter()
            for m in atoms.values():
                if e not in m:
                    residual.update(m)
            assert Z==residual+rows[e]
            assert sum(v*self.p[i] for i,v in residual.items())==14*(n_atoms-Z[e])
            target=rows[e]+Counter({i:Z[e] for i in self.X})
            pins={e}|{v//2 for v in self.edges[e]}
            for b in (0,1):
                projected=Counter()
                mass=0
                for s,seg in self.segments.items():
                    good={r for r in range(64) if e in atoms[s,r]}
                    if not good:
                        continue
                    positions={seg.index(i) for i in self.blocks[e]}
                    hole=next(i for i in range(1,6) if i not in positions
                              and (seg[i]%2 if max(positions)<i else (seg[i]+1)%2)==b)
                    a0,a1=1<<(hole-1),1<<hole
                    while good:
                        bits=min(good)
                        four={bits,bits^a0,bits^a1,bits^a0^a1}
                        assert len(four)==4 and four<=good
                        good-=four
                        wanted=Counter({i:4 for i in self.X})
                        for code in four:
                            wanted.update(atoms[s,code])
                        got=Counter()
                        for route in (0,1):
                            H=self.build(s,bits,hole,route)
                            cnt=Counter(H)
                            assert all(cnt[i]==1 for i in pins)
                            costs[self.fee(H)]+=1
                            for v in self.edges[e]:
                                hist[self.verify_lift(H,v,b)]+=1
                            got.update(H)
                            got.update(H)
                            mass+=2
                            count+=1
                        assert got==wanted
                        pairs+=1
                        projected.update(got)
                assert mass==Z[e] and projected==target
        print('G vertices,edges,non-X',self.n,len(self.edges),len(self.non))
        print('ordinary atoms',n_atoms,'non-X mass counts over atoms',sorted(Counter(Z[e] for e in self.non).items()))
        print('groups of four',pairs,'integer projections',count,'fees',sorted(costs.items()))
        print('explicit lifts by odd component lengths',sorted(hist.items()))
        if self.ring:
            pm=[i for i in self.X if i%4]+[self.eid(8*((j-1)%self.k)+1,8*j) for j in range(self.k)]
            assert self.is_pm(pm) and self.fee(pm)==self.k//2 and self.fee(pm)%2==1
            print('odd witness cost',self.fee(pm),'non-X edge IDs',sorted(set(pm)-self.X))


if __name__=='__main__':
    for k in map(int,sys.argv[1:] or ['7','30']):
        Instance(k,k!=7).verify()
