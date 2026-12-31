from ultra_check_21_path import *
def A(i,j):return (2*i,2*j)
def B(i,j):return (2*i+1,2*j+1)
def chain(m):
    return [A(0,2),B(0,1),B(1,2),B(2,4)]+[A(2*i-1,2*i) for i in range(2,m)]+[B(2*i-1,2*i+2) for i in range(2,m)]+[B(2*m-2,2*m+1),A(1,2*m-1),A(1,2*m+1)]
if __name__=='__main__':
 for m in range(3,10):
    n=2*m+2
    S=chain(m)
    W=[n+1]*n+[1]*len(S)
    a=find(n,S,W)
    print(n,S,a and (a[0],len(a[1])))
    if a: test(n,S,W,True)
