from check_tree_cycle import all_pm
from itertools import product,permutations,combinations
from cycle_span import pc,bits
from collections import Counter
import highspy as hs
E=[(i,i+5) for i in range(5)]+[(i+5*j,5*j+((i+j+1)%5)) for j in range(2) for i in range(5)]
def enum(E):
    return [sum(1<<i for i in M) for _,_,M in all_pm(10,[(a,b,0,0) for a,b in E])]
def solve(A,charges,need=True,verbose=False):
    n=len(A)
    selected=sum(1<<(a%5) for a,b in A)
    y=((1<<n)-1)<<15 | (31^selected)
    row=enum(E+A)
    cost=hs.Highs();cost.setOptionValue('output_flag',False);cost.setOptionValue('threads',1)
    w=cost.addVariables(15+n,lb=-hs.kHighsInf)
    def c(s):return sum(w[j] for j in bits(s))
    for i in range(5):cost.addConstr(w[i]==0)
    cost.addConstr(c(y)>=1);cost.addConstr(c(y)>=c(32767)+1)
    for p in row:
        if p in (y,31):continue
        r=pc(p&charges)%2
        cost.addConstr(c(p)>=c(y)*r+int(need))
    cost.run()
    if cost.getModelStatus()==hs.HighsModelStatus.kOptimal:
        if verbose:
            vals=cost.getSolution().col_value
            print(A,charges>>15,'W',vals,'p',[i for i in bits(charges)])
            print([(list(bits(p)),sum(vals[i] for i in bits(p)),pc(p&charges)%2) for p in row])
        return True
    return False
def patterns(n):
    for I in combinations(range(5),n):
        for v in permutations(I[1:]):
            order=(I[0],)+v
            if n>=3 and v[0]>v[-1]:continue
            for p in product(range(2),repeat=n):
                A=[(order[i]+5*p[i],order[(i+1)%n]+5*(1-p[(i+1)%n])) for i in range(n)]
                for j in range(1<<n):
                    if pc(j)%2:
                        yield A,(31<<5)|(j<<15)
if __name__=='__main__':
    for n in (1,2,3):
        got=Counter()
        for A,p in patterns(n):
            t=solve(A,p,False,False)
            s=solve(A,p,True,False) if t else False
            if s and not got[t,s]:solve(A,p,True,True)
            got[t,s]+=1
        print(n,got)
