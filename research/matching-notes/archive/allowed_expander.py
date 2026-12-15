"""Section 67. Central exact matching on subcubic expanders with all edges allowed.

Call build(half_ring.build(n,E,r)) with the default unflipped half ring.
The ring's edge numbers are unchanged. The parity exception is the last edge.
"""
from dataclasses import dataclass
from math import isqrt
if __package__:
    from .half_ring import _check
else:
    from half_ring import _check


@dataclass
class Allowed:
    ring:object
    side:int
    s:int
    n:int
    edges:tuple
    phi:bytes
    extra:tuple
    rooms:tuple
    cloud:tuple
    order:tuple

    @property
    def target(self):
        return self.n//4

    @property
    def cut(self):
        return 2*self.ring.k+len(self.ring.chords)

    def modes(self,red,alternate=False):
        """Use red orientation on the groups in red."""
        for z in (0,1):
            for i in self.order:
                yield from self.rooms[z][i][2 if z in red else int(alternate)]

    def lift(self,M,active=0,alternate=False):
        if active not in (0,1):
            raise ValueError("choose one active group")
        W = self.ring.lift(M)+tuple(self.modes((active,),alternate))
        return _check(self.n,self.edges,self.target,W)

    def project(self,W):
        H = _check(self.n,self.edges,self.target,W)
        return self.ring.project(e for e in H if e<self.cut)

    def release(self,index=0):
        """A nontarget perfect matching using a designated extra link.

        For a link to an original pair both attachment edges are used.
        """
        i,j,links,pair = self.extra[index]
        ids = list(links)+[len(self.edges)-1]
        ids.extend(2*v for v in range(self.ring.k) if v!=pair)
        p = self.order.index(0)
        seq = self.order[p+1:]+self.order[:p]
        for z,h in enumerate((i,j)):
            ids.extend(self.rooms[z][0][3])
            red = False
            for a in seq:
                if a==h:
                    red = True
                ids.extend(self.rooms[z][a][2 if red else 0])
        return tuple(sorted(ids))


def build(ring):
    k = ring.k
    if k%4:
        raise ValueError("expected a multiple of four pairs")
    side = isqrt(k-1)+1
    clouds = side**2
    s = 6*clouds
    n = 2*k+2*(6*s+4)
    E = list(ring.edges())
    phi = bytearray(n)
    cloud = [-1]*n
    for i in range(k):
        phi[2*i],phi[2*i+1] = i%2,1-i%2
    touch = {x//2 for u,v in ring.chords for x in (u,v)}
    for i in range(k):
        j = (i+1)%k if i in touch else i
        if j in touch:
            raise ValueError("expected separated chord positions")
        # Pairs carrying chords have arcs to and from the cloud cores.
        # They are counted separately in the expansion bound.
        if i not in touch:
            cloud[2*i] = cloud[2*i+1] = j

    def add(u,v,w):
        E.append((u,v,w))
        return len(E)-1

    def base(z):
        return 2*k+(6*s+4)*z

    def room(z,i):
        # h,a,b,c for room 0; L,U,R,a,b,c for an ordinary room.
        return base(z) if not i else base(z)+4+6*(i-1)

    def port(z,i):
        return room(z,i)+2 if i else room(z,0)

    order = (1,2,3,0)+tuple(range(4,s+1))
    rooms = ({},{})
    for z in (0,1):
        for i,d in zip(order,order[1:]+order[:1]):
            if not i:
                h = room(z,0)
                a,b,c = h+1,h+2,h+3
                phi[h:h+4] = bytes((1-z,z,1-z,z))
                cloud[h:h+4] = [0]*4
                blue = (add(h,a,0),add(b,c,0))
                red = (add(a,c,1),add(b,port(z,d),1))
                rooms[z][0] = (blue,blue,red,(add(a,b,0),))
            else:
                L = room(z,i)
                U,R,a,b,c = range(L+1,L+6)
                f = z^(i%2)
                phi[L:L+6] = bytes((f,f,1-f,1-f,1-f,f))
                cloud[L:L+6] = [(i-1)//6]*6
                ur = add(U,R,0)
                blue = (ur,add(L,a,0),add(b,c,0))
                alt = (ur,add(L,b,0),add(a,c,0))
                red = (add(L,U,1),add(a,b,1),add(c,port(z,d),1))
                rooms[z][i] = (blue,alt,red)
    extra = []
    def cross(i,j):
        extra.append((i,j,(add(port(0,i),port(1,j),0),),-1))

    for v in range(clouds):
        x,y = divmod(v,side)
        cross(6*v+1,6*v+1)
        if v<k and v not in touch:
            u = 6*v+2
            x1 = 2*v+int(phi[2*v]==phi[port(0,u)])
            extra.append((u,u,(add(port(0,u),x1,0),add(port(1,u),x1^1,0)),v))
        # Four affine permutations. Their source and target use distinct ports.
        for b in (0,1):
            w = ((x+2*y+b)%side)*side+y
            cross(6*v+3+b,6*w+3+b)
            w = x*side+(y+2*x+b)%side
            cross(6*v+5+b,6*w+5+b)
    add(room(0,0)+3,room(1,0)+3,1)
    if any((1^phi[u]^phi[v])!=w for u,v,w in E[:-1]):
        raise ValueError("parity potential failed; use an unflipped ring")
    assert (1^phi[E[-1][0]]^phi[E[-1][1]])!=E[-1][2]
    return Allowed(ring,side,s,n,tuple(E),bytes(phi),tuple(extra),rooms,tuple(cloud),order)
