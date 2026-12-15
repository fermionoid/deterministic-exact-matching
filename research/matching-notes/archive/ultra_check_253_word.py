"""Independent pin-pattern enumeration and the 280-position monotone countercheck."""
from itertools import combinations,product
from collections import Counter
from ultra_check_253_audit import verify,verts
import four_defects as main

def recover(s):
    p,x,y=main.word(s)
    V=verts(p)
    n=len(s)
    t=sum(s[i]!=s[i-1] for i in range(n))
    assert V==set(range(4*n+5*t)) and len(V)==2*len(p)
    assert all(abs(a-b)>=2 for a,b in p)
    assert len(x)==len(y)==n//2+t
    assert all(u+1==v for u,v in x|y)
    A=verts(x); B=verts(y)
    assert len(A)==len(B)==2*len(x)
    assert all((u in A)==(v in A) and (u in B)==(v in B) for u,v in p)
    # Recover segments by looking at the common zeroes only.
    parts=[]
    for i in sorted(A|B):
        if not parts or i!=parts[-1][-1]+1:parts.append([])
        parts[-1].append(i)
    assert len(parts)==n+t
    assert all(len(J) in [2,3] for J in parts)
    assert all(J[1] in (A&B) for J in parts if len(J)==3)
    assert all({J[0],J[-1]}<=A^B for J in parts)
    assert ''.join('+' if J[0] in B else '-' for J in parts if len(J)==2)==s
    return (p,x,y,A,B,parts)

def defect(p,U):
    return sum((i in U)!=(j in U) for i,j in p)

def count(seq):
    return sum(seq[i]!=seq[i-1] for i in range(len(seq)))

def small():
    c=Counter()
    for n in [2,4,6,8,10]:
        for fill in combinations(range(n),n//2):
            s=''.join('+' if i in fill else '-' for i in range(n))
            p,x,y,A,B,parts=recover(s)
            verify(p,x,y)
            c['words']+=1
            if n>6:continue
            for bits in product([0,1],repeat=len(parts)):
                # All positions with equal initial and final coverage are pinned.
                # Isolated 2-segments admit none/full, 3-segments admit left/right.
                U={v for J,b in zip(parts,bits) for v in J if v in (B if b else A)}
                if len(U)!=len(A):continue
                r=[b for b,J in zip(bits,parts) if len(J)==2]
                assert defect(p,U)==count(bits)>=count(r)
                assert sum(b*(1 if a=='+' else -1) for b,a in zip(r,s))==0
                c['pinned_states']+=1
    print('lift',c)

def test280():
    s=('+'*10+'-'*12+'+'*10+'-'*3)*7+'-'*35
    p,x,y,A,B,parts=recover(s)
    # A fixed recipe for each 35-step block from left to right.
    # Use the final 35 minuses from RIGHT to left.
    ops=[]
    for k in range(7):
        st=35*k
        ops.extend((st+j,279-5*k-j) for j in range(5))
        for center,length in [(10,5),(22,7),(32,3)]:
            ops.extend((st+center-1-j,st+center+j) for j in range(length))
    orig=[i for i,J in enumerate(parts) if len(J)==2]
    assert len(orig)==280
    U=set(A)
    M=set(x)
    seen=set()
    peak=0
    nsteps=0
    def flip(S):
        nonlocal M,U,peak,nsteps
        assert not seen.intersection(S)
        seen.update(S)
        old=set(U)
        for i in S:
            J=parts[i]
            for u,v in zip(J,J[1:]):
                if (u,v) in (x^y):M.symmetric_difference_update([(u,v)])
        U=verts(M)
        assert len(U)==len(A)==2*len(M)
        assert len(old^U)<=4
        assert not (old^A)&(old^U)
        z=defect(p,U)
        assert z==count([i in seen for i in range(len(parts))])
        peak=max(peak,z)
        assert peak<=4
        nsteps+=1
    for a,b in ops:
        assert s[a]!=s[b]
        both={orig[a],orig[b]}
        # First flip bridges whose earlier end is already open, then a
        # bridge about to receive both of its ends at this one step.
        for j in sorted(both):
            for i in [(j-1)%len(parts),(j+1)%len(parts)]:
                if i in seen or len(parts[i])!=3:continue
                adj={(i-1)%len(parts),(i+1)%len(parts)}
                if adj&seen:flip([i])
        for i,J in enumerate(parts):
            if len(J)==3 and {(i-1)%len(parts),(i+1)%len(parts)}==both:flip([i])
        flip(both)
    assert M==y and U==B and len(seen)==len(parts)
    print('280-monotone',len(p),len(x),nsteps,peak)
    print('280-main high,back,total',verify(p,x,y))

if __name__=='__main__':
    small()
    test280()

