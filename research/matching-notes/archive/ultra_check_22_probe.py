from ultra_check_22_core import Graph,trees,show

def family(n):
    E=[(2*i,2*i+1,0,0) for i in range(n)]
    E.extend((2*i+1,2*((i+1)%n),1,int(i==0)) for i in range(n))
    L=n-4
    for i,j in [(0,2),(1,n-3),(1,n-1)]+[(k-1,k) for k in range(4,L+1,2)]:
        E.append((2*i,2*j,0,0))
    for i,j in [(0,1),(1,2),(2,4),(L,n-1)]+[(k-1,k+2) for k in range(4,L+1,2)]:
        E.append((2*i+1,2*j+1,0,int(i==1)))
    return E

if __name__=='__main__':
    for n in range(8,18,2):
        G=Graph(2*n,family(n))
        show(G)
