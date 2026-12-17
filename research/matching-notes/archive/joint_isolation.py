"""Jointly isolate one maximum per Boolean family via integer linear optimization.
A Boolean vector is given by a bit set. Each oracle accepts a list of integers.
"""
def joint_isolate(m, oracles):
    s = len(oracles)
    b = [0]*m
    x = [o(b) for o in oracles]
    def inc(z, a):
        if z < 0 or z >> m:
            raise ValueError("invalid mask")
        while z:
            bit = z & -z
            b[bit.bit_length()-1] += a
            z ^= bit
    for z in x:
        inc(z, 1)
    changes = 0
    potential = sum(v*v for v in b)
    while True:
        for i, o in enumerate(oracles):
            w = [(m+1)*v+1-2*((x[i]>>j)&1) for j,v in enumerate(b)]
            y = o(w)
            if y != x[i]:
                inc(x[i], -1)
                inc(y, 1)
                x[i] = y
                changes += 1
                potential_new = sum(v*v for v in b)
                if not potential < potential_new <= m*s*s:
                    raise ValueError("non-optimizing oracle")
                potential = potential_new
                break
        else:
            return x,b,changes
