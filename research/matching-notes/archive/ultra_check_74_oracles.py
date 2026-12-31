"""Independent checks of the public entry, minimum, elimination and reduction."""
import binary_fpt as f
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import reduce
from operator import xor
from random import Random
import sys

R=Random(7401)
counts=Counter()
def need(ok,*msg):
    if not ok:
        raise RuntimeError(msg)

def X(it):
    return reduce(xor,it,0)
def val(cols,s):
    return X(x for i,x in enumerate(cols) if (s>>i)&1)
def known(cols):
    # All feasible cardinalities by an independent DP on actual xor labels.
    arr={0:1}
    for x in cols:
        nex=arr.copy()
        for a,bit in arr.items():
            nex[a^x]=nex.get(a^x,0)|(bit<<1)
        arr=nex
    return arr
def check_entry(cols,k,y,table):
    s=f.solve(cols,k,y)
    exist=k>=0 and bool(table.get(y,0)>>k&1)
    need((s is not None)==exist,'solve',cols,k,y,s,exist)
    if exist:
        need(len(s)==k and len(set(s))==k and all(0<=j<len(cols) for j in s)
             and X(cols[j] for j in s)==y,'witness',cols,k,y,s)
    counts['solve']+=1

def check_min(cols,k,y,table):
    s=f.minimum(cols,y,k)
    lim=min(k,len(cols))
    exist=lim>=0 and bool(table.get(y,0)&((1<<(lim+1))-1))
    need((s is not None)==exist,'minimum',cols,k,y,s)
    if exist:
        need(s>=0 and s>>len(cols)==0 and s.bit_count()<=k and val(cols,s)==y,'upper witness',cols,k,y,s)
    counts['minimum']+=1

def check_lin(cols,y,table):
    p,free,s=f.lin(cols,y)
    need(1<<len(p)==len(table) and len(p)+len(free)==len(cols),'rank')
    P=sum(1<<j for j in p)
    need((s is not None)==(y in table) and (s is None or (s&~P==0 and val(cols,s)==y)),'lin')
    need(len(set(j for j,z in free))==len(free),'kernel duplication')
    for j,z in free:
        need(z&~P==1<<j and val(cols,z)==0,'kernel vector')
    counts['lin']+=1

def check_reduction(cols,k,y,table):
    problem=f.reduce_to_masks(cols,k,y)
    hits=0
    if problem is not None:
        (C,w,T,t),decode=problem
        need(len(C)==len(cols)-k,'dimension')
        for s in range(1<<len(C)):
            if val(T,s)!=t:
                continue
            need(s.bit_count()%2==0,'reduction parity')
            if 2*(s&(w^val(C,s))).bit_count()!=s.bit_count():
                continue
            ids=decode(s)
            need(len(set(ids))==len(ids)==k and X(cols[j] for j in ids)==y,'decode')
            hits+=1
    need(bool(hits)==bool((table.get(y,0)>>k)&1),'reduction',cols,k,y,hits)
    counts['decode']+=hits
    counts['reductions']+=1

def minimum_tests():
    for r in range(5):
        B=[1<<j for j in range(r)]
        opts=[x for x in range(1,1<<r) if x.bit_count()>1]
        for n in range(len(opts)+1):
            for sub in combinations(opts,n):
                cols=B+list(sub)
                R.shuffle(cols)
                table=known(cols)
                for y in range(1<<r):
                    for k in range(r+1):
                        check_min(cols,k,y,table)
    for r in range(4,13,2):
        cols=[1<<i for i in range(r)]+[3<<i for i in range(0,r,2)]
        tab=known(cols)
        for k in range(r+1):
            check_min(cols,k,(1<<r)-1,tab)
    # An overshoot in one greedy step, and exactly 2b greedy steps.
    cols=[1<<i for i in range(12)]+[4095]
    check_min(cols,9,4095,known(cols))
    for _ in range(500):
        cols=[R.getrandbits(7)<<145 for _ in range(R.randrange(22))]
        R.shuffle(cols)
        tab=known(cols)
        for y in [0,1,R.choice(list(tab)),R.randrange(128)<<145]:
            check_lin(cols,y,tab)
            for k in [-1,0,1,3,5,7,1<<100]:
                check_min(cols,k,y,tab)

def solve_tests():
    for m in range(7):
        for cols in combinations_with_replacement(range(8),m):
            tab=known(cols)
            for k in range(m+1):
                for y in range(8):
                    check_entry(cols,k,y,tab)
    for _ in range(800):
        m=R.randrange(1,15)
        r=R.randrange(1,13)
        labels=[(R.getrandbits(301)<<r) | 1<<j for j in range(r)]
        translate=R.getrandbits(400)
        cols=[translate^val(labels,R.getrandbits(r)) for i in range(m)]
        if m>=3 and R.getrandbits(1):
            cols[-1]=cols[0]
        tab=known(cols)
        k=R.randrange(m+1)
        for k1 in (k,m-k):
            for y in [X(R.sample(cols,k1)),R.choice(list(tab)),0,1<<600]:
                check_entry(cols,k1,y,tab)
        check_entry(cols,-1,0,tab)
        check_entry(cols,m+1,0,tab)
        small=min(k,m-k)
        if small and len(known([u^cols[0] for u in cols]))>1<<small and m-small<=10:
            for y in [X(R.sample(cols,small)),R.choice(list(tab)),1<<600]:
                check_reduction(cols,small,y,tab)
    for k in range(3,8):
        cols=[1<<i for i in range(2*k-1)]
        cols.append(X(cols))
        tab=known(cols)
        for _ in range(6):
            R.shuffle(cols)
            for y in [X(cols[:k]),X(cols[:k-2]),0,1,1<<(2*k+7)]:
                check_entry(cols,k,y,tab)
                check_reduction(cols,k,y,tab)
    for m in [0,1,2,5]:
        vals=[0]*m
        for k in [-1,0,m,m+1,1<<80]:
            check_entry(vals,k,0,known(vals))

if __name__=='__main__':
    minimum_tests()
    solve_tests()
    print('debug',__debug__,dict(counts))
