#include <iostream>
#include <algorithm>
#include <numeric>
#include <vector>
#include <random>
using namespace std;
int n,pi[60],q[60],inv[60],mn[60],sg[60],cc[60],L[60];
int cnt;
unsigned long long tab[60];
void dp(int k,unsigned long long used,int d,int cost,int minus){
    if(k==n){
        if(mn[d]>cost){mn[d]=cost;sg[d]=cc[d]=0;}
        if(mn[d]==cost){sg[d]+=minus?-1:1;cc[d]++;}
        return;
    }
    int j=pi[k];
    int a[3]={k,j,(j+1)%n};
    for(int h=0;h<3;h++){
        if((k==q[n-1] && h) || (j==n-1 && h==2))continue;
        int x=a[h];
        if((used>>x)&1)continue;
        auto v=used|(1ULL<<x);
        if((v&tab[k])!=tab[k])continue;
        dp(k+1,v,d+(h!=0),cost+(h==2),minus^__builtin_parityll(used>>(x+1)));
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]);mt19937 rnd(atoi(argv[2]));iota(q,q+n,0);
    int iter=atoi(argv[3]);
    for(int i=1;i<=iter;i++){
        shuffle(q,q+n,rnd);
        for(int j=0;j<n;j++)pi[q[j]]=q[(j+1)%n];
        bool ok=true;
        for(int j=0;j<n;j++)if(j!=q[n-1] && pi[j]+1==j)ok=false;
        if(!ok)continue;
        for(int j=0;j<n;j++)inv[pi[j]]=j;
        fill(tab,tab+n,0ULL);
        for(int j=0;j<n;j++){
            int h=max(j,inv[(j+n-1)%n]);h=max(h,inv[j]);
            tab[h]|=1ULL<<j;
        }
        fill(mn,mn+n+1,999);dp(0,0,0,0,0);
        int s=0;
        for(int d=0;d<=n;d++){
            if(mn[d]>n)continue;
            while(s>=2 && (mn[d]-mn[L[s-1]])*(L[s-1]-L[s-2])<=(mn[L[s-1]]-mn[L[s-2]])*(d-L[s-1]))s--;
            L[s++]=d;
        }
        for(int j=1;j<s;j++)if(cc[L[j]]>1&&!sg[L[j]]){
            cout<<"index "<<i<<" d "<<L[j]<<" n "<<n<<" q0 "<<q[0]<<" p ";
            for(int j=0;j<n;j++) cout<<pi[j]<<' ';
            cout<<endl;
            for(int j=0;j<=n;j++)if(mn[j]<999)cout<<j<<" "<<mn[j]<<" "<<sg[j]<<" "<<cc[j]<<endl;
            return 0;
        }
        cnt++;
    }cout<<"none "<<n<<" "<<cnt<<endl;
}
