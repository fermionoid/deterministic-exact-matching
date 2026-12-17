#include <algorithm>
#include <iostream>
#include <vector>
#include <numeric>
#include <array>
#include <map>
using namespace std;
int n,perm_[50],mate_[100],active[100],walked[100];
bool single(int h){
    int x=0;
    for (int j=1;j<=n;++j){x=(perm_[x]+h)%n;if(x==0)return j==n;}
    return false;
}
array<int, 5> calc(int S) {
    for(int i=0;i<n;i++){
        int a=i*2,b=perm_[i]*2+1;
        active[a]=(S>>i)&1;
        active[b]=-active[a];walked[a]=walked[b]=0;mate_[a]=b;mate_[b]=a;
    }
    int c=0,z=0,d=0,mx=0,total=0;
    for(int i=0;i<2*n;i++)if(!walked[i]){
        c++;int v=0,x=i;
        do{
            v+=active[x];
            walked[x]=1;
            x=((active[x]?mate_[x]:x)+1)%(2*n);
        }while(x!=i);
        z+=(v==0);
        d+=abs(v);
        mx=max(mx,abs(v));
        total+=v;
    }
    if(total!=0)abort();
    return {c,z,d/2,mx,S};
}
int main(int argc,char**argv){
    n=atoi(argv[1]); int lim=argc==3?atoi(argv[2]):0,pt=0;
    vector<int>A(n),best(n+1),first(n+1),nno(n+1),nnone(n+1);
    iota(A.begin(),A.end(),0);
    int tried=0;
    do{
        for(int j=0;j<n;j++)perm_[A[j]]=A[(j+1)%n];
        if(!single(1))continue;
        pt++;
        vector<int> G(n+1),W(n+1),Q(n+1),H(n+1,-1);
        for(int s=1;s<(1<<n);s++){
            auto [c,z,d,h,u]=calc(s);
            int k=__builtin_popcount(s);
            G[k]|=(k==d);
            W[k]|=!z;
            Q[k]|=(!z && c==2+(k%2==0));
            if(!z)H[k]=max(H[k],d);
        }
        for(int k=1;k<=n;++k){
            if(!W[k] && !first[k]){
                cout<<"missing "<<k<<" on ";for(int i=0;i<n;++i)cout<<perm_[i]<<" ";cout<<endl;
                first[k]=1;
            }
            nno[k]+=!G[k];nnone[k]+=!W[k];
            if(W[k]&&!Q[k])best[k]++;
        }
        tried++;
        if(lim&&tried>=lim)break;
    }while(next_permutation(A.begin()+1,A.end()));
    cout<<"n,orders "<<n<<" "<<pt<<endl;
    for(int k=1;k<=n;k++)cout<<k<<" no "<<nno[k]<<" nc "<<nnone[k]<<" non-min "<<best[k]<<endl;
}
