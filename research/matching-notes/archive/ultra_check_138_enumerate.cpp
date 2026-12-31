// Enumerate all retained k-sets containing label zero, in A order with odd gaps.
// Work directly with the parity of their restricted permutation in B.
#include <array>
#include <vector>
#include <iostream>
#include <numeric>
#include <algorithm>
#include <cassert>
using namespace std;
using L=long long;
int n,s,k;
int a[32],b[32];
vector<int> pos;
L tested,plusN,minusN;
int signall;
vector<L> signedPairs;
void visit(int j){
    if(j==k){
        ++tested;
        int sign=signall;
        b[0]=0;
        for(int i=1;i<k;i++){
            int x=pos[a[i]],p=i;
            while(b[p-1]>x){sign=-sign;b[p]=b[p-1];--p;}
            b[p]=x;
        }
        for(int i=1;i<k;i++)if((b[i]^i)%2)return;
        if(sign>0)++plusN;else ++minusN;
        for(int i=1;i<k;i++)signedPairs[a[i]]+=sign;
        return;
    }
    for(int v=a[j-1]+1;v<=n-(k-j);v+=2){
        a[j]=v;
        visit(j+1);
    }
}
void one(int N,int S,int K){
    n=N;s=S;k=K;
    assert(n%2&&k%2&&k<=n&&k<32&&gcd(n,s)==1);
    pos.assign(n,0);
    for(int j=0;j<n;j++)pos[(s*j)%n]=j;
    signall=1;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(pos[j]>pos[i])signall=-signall;
    signedPairs.assign(n,0);tested=plusN=minusN=0;
    a[0]=0;visit(1);
    assert(plusN*n%k==0&&minusN*n%k==0);
    cout<<"n,s,k "<<n<<" "<<s<<" "<<k<<" tested-zero "<<tested<<" plus minus "
        <<plusN*n/k<<" "<<minusN*n/k<<" H[1,2,3,s] "<<signedPairs[1]<<" "<<signedPairs[2]<<" "
        <<signedPairs[3]<<" "<<signedPairs[s]<<endl;
}
int main(){
    one(23,7,5);one(27,4,5);one(43,15,5);
    one(25,4,7);one(49,5,5);one(41,9,7);
    one(487,124,5);
}

