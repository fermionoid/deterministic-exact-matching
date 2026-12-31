// Exhaust all chord matchings on [0,2*m), test for a nonempty vanished layer.
#include <iostream>
#include <cstring>
#include <random>
#include <algorithm>
using namespace std;
const int N=60,mod=1000003;
int n,m,allSimple;
int mate[N],delta[N],chord[N],road[N],inv[N],nzero[N],sums[N],unit[N],spec[N];
long long graphs,good[N],bal[N],head[N],full[N],mid[N],printed;
int mode=0, trial;
using Mask=unsigned long long;
inline Mask bit(int x){return 1ULL<<x;}
inline int pos(Mask s){return __builtin_ctzll(s);}
inline int pc(Mask s){return __builtin_popcountll(s);}
inline int mul(int a,int b){return (long long)a*b%mod;}
inline int power(int a,int k){
    int r=1;
    for(;k;k>>=1){if(k&1)r=mul(r,a);a=mul(a,a);}
    return r;
}
inline int add(int x,int y){int z=x+y;return z>=mod?z-mod:z;}
inline int sub(int x,int y){int z=x-y;return z<0?z+mod:z;}
template<int kind> void pm(Mask s,int t,int sign,int prod){
    if(!s){
        if constexpr(kind==0){
            nzero[t]++;
            unit[t]+=sign;
            sums[t]=add(sums[t],sign==1?prod:mod-prod);
        }else spec[t]=add(spec[t],sign==1?prod:mod-prod);
        return;
    }
    int i=pos(s);
    s^=bit(i);
    if(s&bit(i+1))pm<kind>(s^bit(i+1),t,sign,kind==2?mul(prod,road[i]):prod);
    int j=mate[i];
    if(s&bit(j))pm<kind>(s^bit(j),t+1, pc(s&(bit(j)-1))%2?-sign:sign,mul(prod,kind?chord[i]:inv[i]));
}
void eval(int z,int l,int endpoint,bool leading){
    int d=0;
    for(int i=0;i<n;i++){
        if(mate[i]>i){
            int a=endpoint?mate[i]:i;
            chord[i]=power(sub(z,a),mod-2);
            d=add(d,chord[i]);
        }else d=sub(d,chord[mate[i]]);
        road[i]=sub(l,d);
    }
    fill_n(spec,m+1,0);
    if(leading)pm<1>(bit(n)-1,0,1,1);
    else pm<2>(bit(n)-1,0,1,1);
}
void show(int t,const char *kind){
    cout<<kind<<" "<<n/2<<" "<<t<<" "<<nzero[t]<<"  ";
    for(int i=0;i<n;i++)if(i<mate[i])cout<<i<<","<<mate[i]<<" ";
    cout<<endl;
}
void inspect(){
    ++graphs;
    fill_n(nzero,m+1,0);
    fill_n(unit,m+1,0);
    fill_n(sums,m+1,0);
    pm<0>(bit(n)-1,0,1,1);
    for(int i=0;i<=m;i++)if(nzero[i]){
        ++good[i];
        if(unit[i])continue;
        ++bal[i];
        if(sums[i])continue;
        eval(mod-37,0,0,true);
        if(spec[i])continue;
        ++head[i];
        if(printed++<10)show(i,"LEAD");
        eval(mod-37,123,0,false);
        if(spec[i])continue;
        ++mid[i];
        eval(101,77,0,false);
        if(spec[i])continue;
        ++full[i];
        show(i,"CAND");
    }
}
void visit(Mask s){
    if(!s){inspect();return;}
    int i=pos(s);
    s^=bit(i);
    for(Mask a=s&~(allSimple?bit(i+1):0ULL);a;a&=a-1){
        int j=pos(a);
        mate[i]=j;mate[j]=i;
        visit(s^bit(j));
    }
}
int main(int ac,char**av){
    if(ac<2)return 1;
    m=atoi(av[1]);n=2*m;
    if(n>=N||m<=0)return 1;
    allSimple=ac>2?atoi(av[2]):1;
    for(int i=0;i<n;i++)inv[i]=power(mod-1-i,mod-2);
    visit(bit(n)-1);
    cerr<<"m "<<m<<" simple "<<allSimple<<" graphs "<<graphs<<"\n";
    for(int i=0;i<=m;i++)cerr<<i<<" "<<good[i]<<" "<<bal[i]<<" "<<head[i]<<" "<<mid[i]<<" "<<full[i]<<"\n";
}
