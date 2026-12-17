// Enumerate masked tridiagonal matrices at two specializations.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <cstdlib>
#include <vector>
using namespace std;
using I=long long;
const I P=1000000007;
I pw(I a,I b){I x=1;for(;b;b>>=1,a=a*a%P)if(b&1)x=x*a%P;return x;}
const int N=32,R=4*N+7,M=2*N+3;
struct Comp{I v[2];};
Comp A[N][R],quotient[N];
int low[N],high[N],d[N],perm[N],len;
unsigned long long cm[N];
bool nz[N][R];
void walk(int t,int mainset){
    if(t>=len)return;
    for(int u=-2;u<3;u++){
        int next=0;
        for(int x=0;x<2;x++)if(mainset>>x&1)for(int y=0;y<2;y++)
            if(0<=x+y+u&&x+y+u<=2)next|=1<<y;
        if(!next)continue;
        d[t-1]=u;
        low[t+1]=min(low[t],low[t-1]+u);high[t+1]=max(high[t],high[t-1]+u);
        cm[t+1]++;
        for(int j=low[t+1];j<=high[t+1];++j){
            bool a=low[t]<=j&&j<=high[t]&&nz[t][j];
            bool b=low[t-1]<=j-u&&j-u<=high[t-1]&&nz[t-1][j-u];
            nz[t+1][j]=(a||b);
            if(!a&&!b)continue;
            for(int k=0;k<2;k++){
                I x=a?A[t][j].v[k]:0;
                I y=b?A[t-1][j-u].v[k]:0;
                A[t+1][j].v[k]=(x+P*P-quotient[t-1].v[k]*y)%P;
            }
            if(!A[t+1][j].v[0]&&!A[t+1][j].v[1]){
                cout<<"found "<<t+1<<" target delta "<<j-M<<" order ";
                for(int i=0;i<=t;i++)cout<<perm[i]<<",";
                cout<<" d ";for(int i=0;i<t;i++)cout<<d[i]<<",";
                cout<<endl;exit(0);
            }
        }
        walk(t+1,next);
    }
}
int main(int argc,char**argv){
    len=atoi(argv[1]);
    iota(perm,perm+len,0);
    for(int i=0;i<2;i++){low[i]=high[i]=M;nz[i][M]=true;A[i][M].v[0]=A[i][M].v[1]=1;}
    do{
        for(int j=0;j<len-1;j++)for(int k=0;k<2;k++){
            I L=k?5639437:5278237;
            quotient[j].v[k]=(L+pw(2,perm[j]))*pw(L+pw(2,perm[j+1]),P-2)%P;
        }
        walk(1,3);
    }while(argc>2&&next_permutation(perm,perm+len));
    cout<<"band "<<len<<" cases "<<cm[len]<<endl;
}
