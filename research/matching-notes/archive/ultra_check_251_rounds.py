"""Exact small checks for the two-boundary and four-boundary questions."""
from itertools import combinations
from collections import Counter


def single(w, report=False):
    n=len(w)
    assert n%2==0 and 2*w.count('+')==n
    starts=set(range(n))
    v=w+w
    for k in range(2,n+1,2):
        bal={i for i in range(n) if 2*v.count('+',i,i+k)==k}
        starts={i for i in bal if any((i+j)%n in starts for j in (0,1,2))}
        if report:
            print(k,sorted(bal),sorted(starts))
        if not starts:
            return False
    return True


def minimum():
    total=0
    for t in range(1,10):
        for rest in combinations(range(1,2*t),t-1):
            w='+'+''.join('+' if i in rest else '-' for i in range(1,2*t))
            assert single(w)
            total+=1
    print('all smaller cases after fixing first sign',total)
    assert not single('+'*7+'-'*5+'+'*3+'-'*5,True)


def two(w):
    # The second circle is monochrome negative with length D.
    # A state consists of a proper clockwise interval (i,l) in the first
    # circle while the second is strictly partial. The extra freedom to
    # begin at *any* interval of imbalance +1 makes this a relaxation.
    n=len(w)
    D=2*w.count('+')-n
    assert D>2
    word=w+w
    reach=set()
    hist=Counter()
    for length in range(1,n):
        for i in range(n):
            j=i+length
            gain=2*word.count('+',i,j)-length
            if not 1<=gain<D:
                continue
            ok=(gain==1)
            for left,right in [(0,1),(1,0),(2,0),(1,1),(0,2)]:
                prev=((i+left)%n,length-left-right)
                if prev in reach:
                    added=word[i:i+left]+word[j-right:j]
                    if added.count('+')==1:
                        ok=True
            if ok:
                reach.add((i,length))
                hist[gain]+=1
    print('circle lengths',n,D,'start states',hist[1],'reachable',len(reach),
          'max gain',max(hist),'required',D-1)
    assert not hist[D-1]


def recursive(c):
    # Record the number of positive positions and the total signed excess.
    P=2
    delta=2
    for i in range(1,c+1):
        copies=4*c*i
        barrier=2*(i-1)*P+3
        P*=copies
        delta=copies*delta-barrier
        assert 2*delta>=P
    return 2*P


if __name__=='__main__':
    minimum()
    p='+'*10+'-'*12+'+'*10+'-'*3
    two(p*7)
    q=p[1:]
    two(p*3+q+p*2+q)
    for c in range(1,9):
        print('cut bound',c,'one circle construction length',recursive(c))

