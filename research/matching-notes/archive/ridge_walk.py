"""Connected common-ridge graph for two cyclic orders, breadth-first search.
Full search is exact but need not be polynomial. Merging endpoints alone
is an optional experiment and may only certify a returned positive witness.
"""
from collections import deque
from operator import index


def labels(S):
    while S:
        u=S & -S
        S -= u
        yield u.bit_length()-1


def paired(A,p):
    j=A.index(p)
    B=A[j+1:]+A[:j]
    return {v:w for i,h in zip(B[::2],B[1::2]) for v,w in ((i,h),(h,i))}


def start_ridge(A,B,d,p):
    left,right=paired(A,p),paired(B,p)
    r=0
    rem=2*d-1
    for h in A:
        if h==p or (r>>h)&1:
            continue
        u=h
        while True:
            r |= 1<<u
            rem -= 1
            if rem==0:
                return r
            r |= 1<<left[u]
            rem -= 1
            u=right[left[u]]
            if u==h:
                break


class Order:
    def __init__(self,A):
        self.cycle=tuple(map(index,A))
        self.n=n=len(A)
        if n<3 or n%2==0 or sorted(self.cycle)!=list(range(n)):
            raise ValueError("expected a cyclic permutation of 0,...,2m")
        self.idx=[0]*n
        for i,u in enumerate(self.cycle):
            self.idx[u]=i

    def gap(self,R):
        """Return mask of the two completions and mask of odd positions in the odd run."""
        # Only runs starting just after a vacancy have to be considered.
        A=self.cycle
        n=self.n
        answer=None
        for u in labels(R):
            i=self.idx[u]
            if R>>A[i-1]&1:
                continue
            j=i
            mid=0
            while R>>A[j%n]&1:
                if (j-i)%2==0:
                    mid |= 1<<A[j%n]
                j+=1
            if (j-i)%2:
                if answer is not None:
                    return None
                answer=((1<<A[i-1])|(1<<A[j%n]),mid)
        return answer

    def tiled(self,Q):
        if Q==(1<<self.n)-1:
            return False
        A=self.cycle
        j=next(i for i,u in enumerate(A) if not (Q>>u&1))
        parity=0
        for i in range(1,self.n+1):
            if Q>>A[(i+j)%self.n]&1:
                parity ^= 1
            elif parity:
                return False
        return True


def walk(A,B,d,p=0,merge=False,start=None):
    A,B=Order(A),Order(B)
    d,p=index(d),index(p)
    if A.n!=B.n or not 1<=d<=A.n//2 or not 0<=p<A.n:
        raise ValueError("incompatible input")
    if start is None:
        R=start_ridge(A.cycle,B.cycle,d,p)
    else:
        R=index(start)
        if R<=0 or R>=1<<A.n or bin(R).count('1')!=2*d-1 or not (A.gap(R) and B.gap(R)):
            raise ValueError("invalid starting ridge")
    queue=deque([(R,0)])
    visited=set()
    seen={R}
    while queue:
        R,z=queue.popleft()
        a,x=A.gap(R)
        b,y=B.gap(R)
        if a&b:
            Q=R|((a&b)&-(a&b))
            if not (A.tiled(Q) and B.tiled(Q)):
                raise ArithmeticError("invalid extension")
            return tuple(labels(Q)),z,len(visited)+1
        key=(a,b) if merge else R
        if key in visited:
            continue
        visited.add(key)
        for add,delete in ((a,y),(b,x)):
            for i in labels(add):
                for j in labels(delete):
                    T=R^(1<<i)^(1<<j)
                    if T not in seen:
                        seen.add(T)
                        queue.append((T,z+1))
    return None,None,len(visited)


if __name__=="__main__":
    from ultra_check_122_linear import instance
    for d in (3,5,7,9,11,13,15,19):
        (A,B),Q=instance(d)
        for compressed in ((True,False) if d<9 else (True,)):
            S,z,c=walk(A,B,d,merge=compressed)
            assert S is None or set(S)==Q
            print(d,compressed,z,c,flush=True)
