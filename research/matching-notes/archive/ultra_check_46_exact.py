"""Discrete certificates for all costs: GF(2) closure after two-copy partitions."""
from ultra_check_46_switch import *
from itertools import combinations_with_replacement
class Model(G):
    # Allow every new call creating a path to use fresh parallel copies.
    fresh=True
    def run(self,base,repairs,stats):
        stats['cases']+=1
        P=pms(self.d,self.f,self.E)
        def xor(A):
            x=0
            for p in A:x^=p
            return x
        W=[base]+[[a for t,a in enumerate(base) if t not in (i,j)]+list(B) for (i,j),B in repairs]
        force=[xor(X)^xor(base) for X in W]
        def closed():return len(rank(force))==len(rank(force+[xor(base)]))
        pm=[p for p in P if p]
        use=[[p for p in pm if p>>j&1] for j in range(len(self.E))]
        @lru_cache(None)
        def decomp(R):
            if not any(R):return True
            j=min((j for j,t in enumerate(R) if t),key=lambda j:len(use[j]))
            works=False
            for p in use[j]:
                if not all(R[u] for u in bits(p)):continue
                S=list(R)
                for u in bits(p):S[u]-=1
                if decomp(tuple(S)):
                    works=True;force.append(p)
            return works
        for sep in (0,1):
            for i,j in combinations_with_replacement(range(len(W)),2):
                if bool(i!=j)!=sep:continue
                X=W[i]+W[j]
                decomp(tuple(sum(x>>t&1 for x in X) for t in range(len(self.E))))
            if closed():
                stats['mixed' if sep else 'own']+=1
                return
        stats['open']+=1
        if stats['open']==1:print('open',self.D, self.E,base,repairs,flush=True)

def run():
    import ultra_check_46_switch as sw, ultra_check_46_chain as ch
    sw.G=ch.G=Model
    s=Counter()
    for k in (4,5,6,7):
        sw.switches(k,s)
        print('switch',k,s,flush=True)
    s=Counter()
    for k in (6,7):
        ch.run(k,s);print('path',k,s,flush=True)
    s=Counter()
    ch.randomwalks(6,s,ch.Random(4645),900)
    print('walks',s,flush=True)
    s=Counter()
    for l,(D,u,v,w) in enumerate(ch.centers(7)):
        for i,j,k,t in product((1,-1),repeat=4):
            for turn in (0,1):
                g=Model(D)
                A=[g.choice(z) if z not in (u,v,w) else 0 for z in range(7)]
                A[u]=g.choice(u,1);A[w]=g.choice(w,2);A[v]=g.path(D[v],[i,2*j][::1-2*turn])
                g.run(A,[((u,v),[A[u],g.choice(v,2*k)]),((v,w),[g.choice(v,t),A[w]])],s)
    print('three',s,flush=True)
if __name__=='__main__':run()
