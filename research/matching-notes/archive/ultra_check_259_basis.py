# Rays indexed by the two bases in Cabello, Estebaranz & Garcia-Alcaine (1996).
from itertools import product, combinations
R={
 (1,2):(0,0,0,1),(1,5):(0,0,1,0),(1,3):(1,1,0,0),(1,7):(1,-1,0,0),
 (2,5):(0,1,0,0),(2,8):(1,0,1,0),(2,4):(1,0,-1,0),
 (3,4):(1,-1,1,-1),(3,6):(1,-1,-1,1),(3,7):(0,0,1,1),
 (4,6):(1,1,1,1),(4,8):(0,1,0,-1),(5,9):(1,0,0,1),(5,6):(1,0,0,-1),
 (6,9):(0,1,-1,0),(7,8):(1,1,-1,1),(7,9):(1,1,1,-1),(8,9):(-1,1,1,1)
}
def dot(x,y):return sum(a*b for a,b in zip(x,y))
if __name__=='__main__':
 for i in range(1,10):
    P=[v for e,v in R.items() if i in e]
    assert len(P)==4 and all(not dot(u,v) for u,v in combinations(P,2))
 for col in product(range(3),repeat=9):
    if all(col[i-1]!=col[j-1] for i,j in R):
        print(col)
        break

