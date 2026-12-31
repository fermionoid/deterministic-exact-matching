"""Exercise Python stack limits independent of exponential branch exhaustion."""
import sys
from itertools import combinations,islice
from porosity import Graph,scale,params

def hit(name, f):
    try:
        x=f()
        print(name,'returned',type(x).__name__)
    except RecursionError as e:
        t=e.__traceback__
        frames=[]
        while t:
            frames.append((t.tb_frame.f_code.co_name,t.tb_lineno))
            t=t.tb_next
        print(name, 'RecursionError',len(frames),frames[:5],frames[-4:])
def sparse(n):
    return [(v,v+1,0) for v in range(0,n,2)]
def dense(n):
    yield from sparse(n)
    for x,y in combinations(range(n),2):
        if x%2 or y!=x+1:yield x,y,0

def main():
    old=sys.getrecursionlimit()
    print(sys.version.split()[0],old)
    # No actual dense allocation needed. The K_n fallback has exactly the
    # same initial chain of calls as the ordered diagonal subgraph tested here.
    for n in (1000,2*old+2):
        G=Graph(n,sparse(n))
        print('order',n,'h',scale(n),'min d passes gate?',params(n,3,scale(n))[0])
        hit('subset',lambda:G.subset(G.V))
        hit('fixed',lambda:next(islice(G.fixed(list(G.E),n//2),n//2,None)))
        hit('perfect',lambda:next(G.perfect(frozenset(G.V))))
    # A direct solve() reproducer with a reduced stack for a cheap mixing phase.
    n=26
    G=Graph(n,dense(n))
    try:
        sys.setrecursionlimit(27)
        hit('complete solve (limit 27)',G.solve)
    finally:
        sys.setrecursionlimit(old)
    print(G.stats)
if __name__=='__main__':main()
