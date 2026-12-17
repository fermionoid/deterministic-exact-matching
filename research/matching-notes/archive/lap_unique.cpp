#include <iostream>
#include <algorithm>
#include <random>
using namespace std;
const int N=32;using mask=unsigned;
int n,a,b;mask L[N],P[N],Q[N];
int low(mask x){return __builtin_ctz(x);}
int pc(mask x){return __builtin_popcount(x);}
int rk(mask *L,int n,mask F){
    mask P[N]={};int r=0;
    for(int i=0;i<n;i++){
        mask z=L[i]&F;
        while(z){
            int j=low(z);
            if(!P[j]){P[j]=z;r++;break;}
            z^=P[j];
        }
    }
    return r;
}
bool viable(mask d){
    fill(P,P+n,0);mask U=0;
    for(int i=0;i<n;i++){
        mask z=L[i]^(d&(1u<<i)),y=1u<<i;
        while(z){
            int j=low(z);
            if(!P[j]){P[j]=z;Q[j]=y;break;}
            z^=P[j];y^=Q[j];
        }
        if(!z)U|=y;
    }
    return U==(1u<<n)-1;
}
bool unique(){
    mask F=(1<<a)-1;
    for(mask d=1;d<(1u<<n);d++){
        if(pc(d&F)==1 || pc(d&~F)==1)continue;
        if(viable(d))return false;
    }
    return true;
}
void edge(int i,int j){
    mask t=(1u<<i)|(1u<<j);
    L[i]^=t;L[j]^=t;
}
void tree(int n,int st,unsigned code){
    int r[N]={},m[N]={};
    for(int j=0;j<n-2;j++){
        r[j]=code%n;code/=n;
        m[r[j]]++;
    }
    for(int j=0;j<n-2;j++){
        int i=0;
        while(m[i])i++;
        edge(i+st,r[j]+st);m[i]--;m[r[j]]--;
    }
    for(int i=0;i<n;i++)if(!m[i]){
        int j=i+1;while(m[j])j++;
        edge(i+st,j+st);break;
    }
}
void fillL(unsigned u,unsigned v,unsigned z){
    fill(L,L+n,0);
    tree(a,0,u);tree(b,a,v);
    for(int i=0;i<a-1;i++)for(int j=a;j<n-1;j++){
        if(z&1){edge(i,j);edge(a-1,j);edge(i,n-1);edge(a-1,n-1);}
        z>>=1;
    }
}
int pw(int n){int w=1;for(int i=2;i<n;i++)w*=n;return w;}
int main(int argc,char**argv){
    mt19937 r(811);
    for(n=6;n<=13;n++)for(a=n/2;a>=3;a--){
        b=n-a;
        long long ct=0,q=0,t=0;
        long long m=1ll<<((a-1)*(b-1)),count=pw(a)*1ll*pw(b)*m;
        for(long long h=0;h<min(4000000ll,count);h++){
            if(count<=4000000)fillL(h/m%pw(a),h/m/pw(a),h%m);
            else fillL(r(),r(),r());
            int k=rk(L,a,~((1<<a)-1));
            if(k<2 || rk(L,n,~0u)!=n-2)continue;
            ct++;
            if(!unique())continue;
            cout<<a<<" "<<b<<" rank "<<k<<" ";
            for(int i=0;i<n;i++)cout<<L[i]<<" ";
            cout<<endl;
            return 0;
        }
        cout<<n<<" "<<a<<" "<<b<<" passed "<<ct<<" of "<<count<<endl;
    }
}
