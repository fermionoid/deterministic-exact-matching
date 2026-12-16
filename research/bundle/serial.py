"""Materialize the serial substitution from serial.md on the two-colour template.

This code implements the fixed-support variant. Input colourings using
the same set of colours give identical uncoloured shapes. The universal
three-symbol encoding in the note is a separate polynomial construction.
"""
from fullrank import Instance,_verify


class Serial:
    def __init__(self,n,edges,r,q=9,bipartite=False):
        if not isinstance(q,int) or q<9:
            raise ValueError("at least nine stages required")
        old=Instance(n,edges,r,bipartite,adjacent=True)
        self.base,self.q,self.target=old,q,old.target
        self.pathkeys={key:path for key,path in old.paths.items() if key[0]=='real'}
        endpoints={}
        skip=set()
        removed=set()
        for key,path in self.pathkeys.items():
            nodes={v for e in path for v in old.edges[e][:2]}
            ends={v for e in (path[0],path[-1]) for v in old.edges[e][:2]}
            pair=key[1:3]
            if pair in endpoints:
                endpoints[pair]&=ends
            else:
                endpoints[pair]=ends
            skip.update(path)
            removed.update(nodes)
        for pair,ends in endpoints.items():
            assert len(ends)==2
            removed.difference_update(ends)
        live=[x for x in range(old.order) if x not in removed]
        pos={u:i for i,u in enumerate(live)}
        self.shore=[old.shore[u] for u in live]
        self.edges=[]
        self.map={}
        for i,(u,v,w) in enumerate(old.edges):
            if i not in skip:
                self.map[i]=self._edge(pos[u],pos[v],w)
        self.wires={}
        for pair,ends in sorted(endpoints.items()):
            u,v=sorted(pos[x] for x in ends)
            cost=sum(old.edges[e][2] for e in self.pathkeys[('real',*pair,0)][::2])
            self.wires[pair]=self._chain(u,v,cost,q+pair[0])
        self.order=len(self.shore)
        if bipartite:
            order=sorted(range(self.order),key=self.shore.__getitem__)
            idx={v:i for i,v in enumerate(order)}
            self.edges=[(min(idx[u],idx[v]),max(idx[u],idx[v]),w) for u,v,w in self.edges]
            self.shore=[self.shore[v] for v in order]
            assert all(u<self.order//2<=v for u,v,_ in self.edges)

    def _edge(self,u,v,w):
        self.edges.append((min(u,v),max(u,v),w))
        return len(self.edges)-1

    def _new(self,right):
        self.shore.append(right)
        return len(self.shore)-1

    def _chain(self,start,end,cost,stages):
        joints=[start]
        for _ in range(stages-1):
            joints.extend([self._new(True),self._new(False)])
        joints.append(end)
        links=[self._edge(joints[2*i-1],joints[2*i],0) for i in range(1,stages)]
        gates=[]
        for i in range(stages):
            u,v=joints[2*i:2*i+2]
            x=[self._new(False) for _ in range(3)]
            y=[self._new(True) for _ in range(3)]
            diag=[self._edge(x[j],y[j],0) for j in range(3)]
            shift=[self._edge(x[j],y[(j+1)%3],0) for j in range(3)]
            meter=self._edge(x[0],v,int(i<cost))
            left=self._edge(u,y[0],0)
            right=self._edge(u,y[2],0)
            on0=[meter,diag[1],left,diag[2]]
            on1=[meter,diag[1],right,shift[2]]
            gates.append(((diag,shift),(on0,on1)))
        return links,gates

    def project(self,ids):
        ids=set(ids)
        _verify(self.order,self.edges,self.target,ids)
        flat=[e for e,f in self.map.items() if f in ids]
        for pair,(links,gates) in self.wires.items():
            use=links[0] not in ids
            for tag in range(2):
                path=self.pathkeys[('real',*pair,tag)]
                flat.extend(path[0 if use and tag==0 else 1::2])
        return self.base.project(flat)

    def _expand(self,flat,choice):
        flat=set(flat)
        ids=[i for e,i in self.map.items() if e in flat]
        for pair,(links,gates) in self.wires.items():
            use=any(self.pathkeys[('real',*pair,tag)][0] in flat for tag in range(2))
            if not use:ids.extend(links)
            for gate in gates:ids.extend(gate[int(use)][choice])
        return sorted(ids)

    def witness(self,original,choice=0):
        return self._expand(self.base.witness(original),choice)

    def cover(self,original):
        for flat in self.base.cover(original):
            for choice in (0,1):
                yield self._expand(flat,choice)

    def edits(self,original):
        """One active-only edge in each stage of each A wire of a solution."""
        _verify(self.base.original_n,self.base.original_es,self.base.r,list(original))
        use=list(original)+[len(self.base.original_es)]
        return [gate[1][0][2] for e in use for gate in self.wires[0,e][1]]
