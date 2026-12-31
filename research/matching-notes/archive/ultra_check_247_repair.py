"""Check whether a projected trace can be reordered using at most one
permanently available outside step (in a second pass, up to two) so that no subsequent periodic window
can be incomplete. Input: stdout from ultra_check_247_priority.
"""
import sys
from collections import Counter

def repair(s, steps):
    I=set(range(-s,s+1))
    def large(R):
        return all(len({v%d for v in R})==d for d in range(2,s+1))
    A={0}
    for a in steps:
        A |= {v+a for v in A}
    if not large(A&I):
        return False
    seen=set()
    def search(left,A):
        R=A&I
        if large(R):
            return True
        if left in seen:
            return False
        seen.add(left)
        for x in sorted(set(left), key=abs):
            if ({v+x for v in R}&I)-R:
                i=left.index(x)
                if search(left[:i]+left[i+1:],A|{v+x for v in A}):
                    return True
        return False
    return search(tuple(sorted(steps)),{0})


def finish(s, steps, d):
    # Try consuming *all* prescribed disjoint steps in an admissible order.
    # For use when the prescribed set leaves both signs, also check that
    # every potential future gcd hits all its residues.
    I=set(range(-s,s+1))
    target=tuple(sorted(steps))
    seen=set()
    def search(left,A):
        R=A&I
        if not left:
            return not d or all(len({v%l for v in R})==l for l in range(d,s+1,d))
        if left in seen:
            return False
        seen.add(left)
        for x in sorted(set(left)):
            if ({v+x for v in R}&I)-R:
                i=left.index(x)
                if search(left[:i]+left[i+1:],A|{v+x for v in A}):
                    return True
        return False
    return search(target,{0})


def another(s,steps,p,g):
    I=set(range(-s,s+1))
    A={0}
    for a in steps:
        A |= {v+a for v in A}
    R=A&I
    d=next(h for h in range(2,g+1) if not g%h and
           all((v in R)==(v+h in R) for v in range(-s,s-h+1)))
    # Keep all originally chosen and one positive outside step. If this
    # leaves any negative step, it is disjoint from the positive step
    # and its magnitude is a multiple of d.
    return finish(s,steps+[p],0) and all(finish(s,steps+[p,-q],d)
                                         for q in range(d,s+1,d))


counts=Counter()
second=Counter()
fails=Counter()
for line in sys.stdin:
    if not line.startswith("possible"):
        print(line.strip(),counts[int(line.split()[0])],second[int(line.split()[0])],fails[int(line.split()[0])],flush=True)
        continue
    header,raw=line.split('trace')
    s,p,q,g=(int(token.split('=')[1]) for token in header.split()[2:])
    steps=list(map(int,raw.split()))
    counts[s]+=1
    if not any(repair(s,steps+[a]) for a in [p,-q]):
        if another(s,steps,p,g):
            second[s]+=1
            continue
        fails[s]+=1
        print('unresolved',line.strip(),flush=True)
