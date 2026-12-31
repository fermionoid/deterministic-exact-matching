"""Construct controlled difficult paths in binary_fpt.py. No dependency on mainline tests."""
import binary_fpt as f
from ultra_check_74_oracles import need, val, X
from collections import Counter
from random import Random

def tr(A):
    return [sum(((a>>j)&1)<<i for i,a in enumerate(A)) for j in range(len(A))]
def ok(C,w,T,t,s):
    return s is not None and 0<=s<1<<len(C) and val(T,s)==t and s.bit_count()==2*((val(C,s)^w)&s).bit_count()
def truth(C,w,T,t):
    # Independent Gray-code enumeration.
    prev=a=v=0
    for j in range(1<<len(C)):
        s=j^(j>>1)
        i=(s^prev).bit_length()-1
        if j:
            a ^= T[i]
            v ^= C[i]
        if a==t and s.bit_count()==2*((w^v)&s).bit_count():
            return True
        prev=s
    return False
def forced(n,h):
    return [1|(2<<i) if i<h else 1 for i in range(n)],(2<<h)-2

def amplify_data(C,w,T,t,tour):
    if tour:
        T=[(a<<1)^((w>>i)&1) for i,a in enumerate(T)]
        t <<= 1
    _,free,s0=f.lin(T,t)
    blocks,parts=f.greedy_blocks(C,w,T,s0,tour)
    seq=f.homogeneous(C,w,T,s0,blocks)
    value=f.amplify(C,w,T,t,s0,free,seq,tour)
    if value is not None and value is not f.FALLBACK:
        need(ok(C,w,T,t,value),'amplify failed')
    return blocks,seq,value

def tournament(tags,flip):
    D=[10,12,9,0]
    h=4
    n=h+4*len(tags)
    rows=D[:]
    for j,x in enumerate(tags,1):
        rows+=[(((1<<(j*4))-1)^x) | (d<<(4*j)) for d in D]
        for i in range(h):
            if x>>i&1:
                rows[i]|=15<<(4*j)
    C=tr(rows)
    T,t=forced(n,4)
    w=15*flip
    blocks,seq,z=amplify_data(C,w,T,t,True)
    y=f.tournament(C,w,T,t)
    if len(tags)==3:
        need(z is f.FALLBACK and len(seq)==1)
        need(truth(C,w,T,t)==(y is not None),'small tournament')
    else:
        need(ok(C,w,T,t,z) and len(seq)>=3)
    need(y is None or ok(C,w,T,t,y),'tournament')
    print('tournament',flip,len(blocks),len(seq),'fallback',z is f.FALLBACK,'answer',y is not None)

def normal(h,m,flip):
    n=h+3*m
    rows=[0]*h+[(1<<(h+3*j))-1 for j in range(m) for i in range(3)]
    C=tr(rows)
    w=((1<<h)-1)*flip
    T,t=forced(n,h)
    b,S,z=amplify_data(C,w,T,t,False)
    need(len(S)==m and ok(C,w,T,t,z) and ok(C,w,T,t,f.masks(C,w,T,t)))
    print('ordinary',flip,len(b),len(S),'weight',z.bit_count())

def equal(m,negative,expected):
    n=4+3*m
    C=[0]*n
    T,t=forced(n,4)
    w=((1<<n)-16)*negative
    b,S,z=amplify_data(C,w,T,t,False)
    mode='fallback' if z is f.FALLBACK else 'none' if z is None else 'hit'
    need(expected==mode,'mode',expected,mode)
    sol=f.masks(C,w,T,t)
    need((sol is not None)==bool(negative) and (sol is None or ok(C,w,T,t,sol)))
    print('equal',m,negative,mode,'answer',sol is not None)

def reservoir():
    # Awkward sign choices with both internal off-diagonal values.
    hist=Counter()
    for r in (2,3,4,5,10):
        n=5+r
        R=(1<<n)-32
        T=[7,11]+[1]*(n-2)
        t=12
        _,free,s0=f.lin(T,t)
        for c in range(2):
            for flip in range(2):
                rows=[8,16,0,16,8]+[(((R^(1<<i))|28)*c) for i in range(5,n)]
                C=tr(rows)
                w=R*c^(((1<<n)-1)*flip)
                sol=f.reservoir(C,w,T,t,s0,free,R,c)
                exists=truth(C,w,T,t)
                if sol is f.FALLBACK:
                    hist['fallback',exists]+=1
                else:
                    need(ok(C,w,T,t,sol) if exists else sol is None)
                    hist['final',exists]+=1
                via=f.masks(C,w,T,t)
                need(ok(C,w,T,t,via) if exists else via is None)
    print('reservoir',dict(hist))

def mixed_colors():
    rng=Random(7403)
    for _ in range(60):
        # Homogeneous internal blocks, with independently varying pair colors.
        m=70
        n=2*m+1
        C=[0]*n
        blocks=[(2*i+1,2*i+2) for i in range(m)]
        for i,(x,y) in enumerate(blocks):
            if rng.randrange(2):
                C[x]|=1
            for j in range(i):
                if rng.randrange(2):
                    C[x]|=1<<blocks[j][0]
                if rng.randrange(2):
                    C[blocks[j][0]]|=1<<y
        seq=f.homogeneous(C,0,[1]*n,1,blocks)
        need(len(seq)>=2 and len({C[x]&1 for x,y in seq})==1)
        colors=set()
        for i,(x,y) in enumerate(seq):
            for u,v in seq[i+1:]:
                colors.add(((C[u]>>x)&1,(C[x]>>v)&1))
        need(len(colors)==1,'color mismatch')
    print('mixed colors',60)

def direct_helper_boundaries():
    # Deliberate violation of implicit helper hypotheses.
    C=[1,1]
    T=[1,3]
    need(f.polar(C)==[0,0] and ok(C,1,T,2,3))
    need(f.tournament(C,1,T,2) is None and f.masks(C,1,T,2)==3)
    D=[10,12,9,0]
    n=13
    C=tr([0]+[((1<<(4*j+1))-1) ^ (d<<(4*j+1)) for j in range(3) for d in D])
    w=(1<<n)-2
    T=[1]+[0]*(n-1)
    need(not truth(C,w,T,1))
    try:
        z=f.tournament(C,w,T,1)
    except AssertionError:
        need(__debug__)
        print('direct non-even tournament raises AssertionError')
    else:
        need(not __debug__ and z==1)
        print('direct non-even tournament returns invalid mask',z)
    need(f.walk([0],[1],0,0,0) is None and f.walk([0],[1],0,0,1)==(0,))
    print('direct helper domain tests confirmed')

if __name__=='__main__':
    for flip in (0,1):
        tournament([0,15,3],flip)
        tournament([0,15,3]*9,flip)
        normal(6,12,flip)
    equal(2,1,'fallback')
    equal(5,1,'hit')
    equal(5,0,'none')
    reservoir()
    mixed_colors()
    direct_helper_boundaries()
