"""Alternating odd path. Positions are 0,...,2n. Number edges of the
backbone by left position, then list all other edges as chords."""
from functools import lru_cache

def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x-=a
def pop(x):return bin(x).count("1")

class Jump:
    def __init__(self,n,chords):
        self.n=n;self.chords=list(chords)
        self.E=[(i,i+1,1-i%2) for i in range(2*n)]+self.chords
        self.at=[[] for i in range(2*n+1)]
        for i,(a,b,c) in enumerate(self.E):
            assert 0<=a<=2*n and 0<=b<=2*n and a!=b and c in (0,1)
            if i>=2*n:
                self.at[a].append((b,c,i))
                self.at[b].append((a,c,i))
        self.red=sum(1<<i for i in range(0,2*n,2))
        self.blue=self.red<<1
        self.base=[sum(1<<i for i in range(0,2*j,2))+sum(1<<i for i in range(2*j+1,2*n,2)) for j in range(n+1)]
    def bounds(self,p):
        L=(p&self.red).bit_length()+1>>1
        u=p&self.blue
        R=(u&-u).bit_length()//2-1 if u else self.n
        return L,R
    def direction(self,h,t,p):
        L,R=self.bounds(p)
        assert 0<=L<=R<=self.n and not (p|p<<1)>>h&1
        z=min(max(L,t),R)
        if h==2*t and t==z:return 0
        if h%2:return -1 if h<2*z else 1
        if h!=2*z:return 1 if h<2*z else -1
        return 1 if t>z else -1
    def steps(self,h,t,p,d):
        used=p|p<<1
        for a in range(h+d,2*self.n+1 if d>0 else -1,2*d):
            if used>>a&1:continue
            left=min(h,a);m=(abs(h-a)+1)//2
            interval=((1<<(2*m))-1)<<left
            before=interval&(self.red if left%2 else self.blue)
            before&=~(1<<(left+2*m-1))
            if (p&interval)&~before:break
            after=interval&(self.blue if left%2 else self.red)
            nxt=(p&~interval)|after
            assert (used|interval)==(nxt|nxt<<1)
            for b,c,e in self.at[a]:
                if (used|interval)>>b&1:continue
                w=t-c+(1-m if left%2 else m)
                if 0<=w<=self.n:yield (b,w,nxt),e,before,after
    def solver(self,limit=None):
        @lru_cache(None)
        def solve(h,t,p=0):
            if limit is not None:
                s=p|p<<1
                if pop(s&~(s<<1))>limit:return None
            d=self.direction(h,t,p)
            if not d:return 0,1,self.base[t],()
            ans=None
            for state,e,add,drop in self.steps(h,t,p,d):
                child=solve(*state)
                if child is None:continue
                k,count,M,S=child
                assert drop&M==drop
                new=(M^drop)|add|(1<<e)
                if ans is None or k+1<ans[0]:
                    ans=k+1,count,new,(e,)+S
                elif ans[0]==k+1:
                    ans=k+1,ans[1]+count,ans[2],ans[3]
            return ans
        return solve
