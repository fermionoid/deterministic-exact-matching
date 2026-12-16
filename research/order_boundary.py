"""Compact examples for order-boundary.md. Only the small checks expand boards."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Board:
    m: int
    k: int
    # The first m rings have charge d. Permute ring labels to change their set.

    @property
    def d(self):
        return self.k*self.m+1

    @property
    def length(self):
        return self.d+1

    @property
    def n(self):
        return self.k*(1+2*self.m*self.length)

    def targets(self):
        if self.k % 8:
            raise ValueError("use k=8h for the two specified targets")
        low = self.m*self.k//8
        high = 6*low
        return (self.d*high+self.length*low, self.d*low+self.length*high)

    def minimum_cap(self):
        """A necessary lower bound for a single choice of orders."""
        if self.k % 8:
            raise ValueError("use k=8h")
        return max(0, (5*self.m+15)//16 - self.k)

    def decode_count(self, t):
        if t < 0:
            return None
        b = t % self.d
        a = t//self.d - b
        if not 0 <= a <= self.m*self.k:
            return None
        return a,b

    def quotas(self, t):
        pair = self.decode_count(t)
        if pair is None:
            return None
        out = []
        for count in pair:
            out.extend(min(self.k,max(0,count-j*self.k)) for j in range(self.m))
        return tuple(out)

    def edge(self, u, v):
        """Color at row u, column v. None means absent."""
        if min(u,v) < 0 or max(u,v) >= self.n:
            raise ValueError("position out of range")
        i, j = u//self.k-1, v//self.k-1
        if i == j:
            return 0
        if i == -1 or j == -1:
            return 0 if max(i,j)%self.length == 0 else None
        r, x = divmod(i,self.length)
        s, y = divmod(j,self.length)
        if r == s and y == (x+1)%self.length:
            return int(x < self.d or r >= self.m)
        return None

    def assigned(self, row, quotas):
        """Column of an actual witness, returned one row at a time."""
        g, pos = divmod(row, self.k)
        if g == 0:
            return row
        r, i = divmod(g-1, self.length)
        if pos >= quotas[r]:
            return row
        return self.k*(1+r*self.length+(i+1)%self.length)+pos

    def edges(self):
        """Yield the expanded input in row order. Avoid expanding large examples."""
        for u in range(self.n):
            g = u//self.k
            if not g:
                blocks = [0]+[1+j*self.length for j in range(2*self.m)]
            else:
                r,i = divmod(g-1,self.length)
                blocks = [g,1+r*self.length+(i+1)%self.length]
                if i==0:
                    blocks.append(0)
            for b in blocks:
                for v in range(self.k*b,self.k*(b+1)):
                    yield u,v,self.edge(u,v)


def summary(h=1, m=512):
    k = 8*h
    if min(h,m) < 1 or m < 64*k:
        raise ValueError("require h >= 1 and m >= 64k")
    board = Board(m,k)
    targets = board.targets()
    cap = board.minimum_cap()
    return dict(rows=board.n, rings=2*m, k=k, d=board.d, targets=targets,
                required_pin_cap_at_least=cap,
                aggregate_counts=[board.decode_count(t) for t in targets])


if __name__ == "__main__":
    import json
    print(json.dumps(summary(),indent=2))
