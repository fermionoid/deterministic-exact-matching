#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
using Mask=uint64_t;
int n,N,mode;
array<int,62> mate;
long long cnt[8]={};
int pos(int x){return (x+N)%N;}
bool simple(int b, int m){
    // Find any closed alternating X+M or Z+M component containing m.
    int u=m,sz=0;
    do {
        u=mate[u]; if(u<0)return true;
        ++sz;u=pos(u+(((u&1)==b)?1:-1));
    }while(u!=m);
    return sz==n;
}
int canonical(){
    for(int b:{1,-1}) for(int k=0;k<N;k++){
        for(int i=0;i<N;i++){
            int v=pos(k+b*i),x=pos(b*(mate[v]-k));
            if(x<mate[i]) return 0;
            if(x>mate[i])break;
        }
    }
    return 1;
}
int minodd(){
    int mn=n;
    for(int i=0;i<N;i++){
        int b=0;
        for(int d=1;d<=n;d++){
            int j=pos(i+d-1);
            b+=(pos(mate[j]-i)<d?-1:1);
            if((d&1)&&d>=3)mn=min(b,mn);
        }
    }
    return mn;
}
bool alt(Mask p){
    if(!p)return true;
    int i=__builtin_ctzll(p);p&=p-1;
    while(p){
        int j=__builtin_ctzll(p);p&=p-1;
        if(!((i^j)&1))return false;
        i=j;
    }
    return true;
}
vector<int> S;
bool factor(int t){
    if(!t)return true;
    for(auto s:S)if((s&(t&-t))&&(s&t)==s&&factor(t^s))return true;
    return false;
}
int spans[64]={};
void add(int x){
    while(x){
        int i=__builtin_ctz(x);
        if(spans[i])x^=spans[i];
        else{spans[i]=x;return;}
    }
}
void check(){
    ++cnt[0];
    if(!canonical())return;
    ++cnt[1];
    int L=minodd();
    if(mode&&L==1)return;
    ++cnt[2];
    Mask chord[30];int k=0;
    for(int i=0;i<N;i++)if(mate[i]>i)chord[k++]=(1ULL<<i)|(1ULL<<mate[i]);
    Mask full=(1ULL<<N)-1;
    int F=(1<<n)-1;
    S.clear(); Mask t=0;
    for(int j=1;j<=F;j++){
        int s=j^(j>>1);
        t^=chord[__builtin_ctz(j)];
        if(s==F||!alt(t))continue;
        if((s&1)&&alt(full^t))return;
        S.push_back(s);
    }
    ++cnt[3];
    if(factor(F))return;
    ++cnt[4];
    fill(spans,spans+n,0);
    for(int s:S)add(s);
    int f=F;
    while(f&&spans[__builtin_ctz(f)])f^=spans[__builtin_ctz(f)];
    if(f)cnt[5]++;
    if(L>1)cnt[6]++;
    if(L>1||n<=9||cnt[4]<=50){
      cout<<n<<" "<<L<<" "<<(f!=0)<<" "<<S.size();
      for(int i=0;i<N;i++)cout<<" "<<mate[i];
      cout<<"\n";
    }
}
void rec(int m){
    while(m<N&&mate[m]>=0)m++;
    if(m==N){check();return;}
    for(int j=m+2;j<N;j++){
        if(mate[j]>=0||(m==0&&j>n))continue;
        if(m>0&&min(j-m,N-j+m)<mate[0])continue;
        mate[m]=j;mate[j]=m;
        if(simple(0,m)&&simple(1,m))rec(m+1);
        mate[m]=mate[j]=-1;
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]);N=n*2;
    mode=argc>=3?atoi(argv[2]):0;
    mate.fill(-1);
    rec(0);
    cerr<<n;
    for(auto v:cnt)cerr<<" "<<v;
    cerr<<"\n";
}
