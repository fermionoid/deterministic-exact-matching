#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Vec=vector<int>;
using Edge=pair<int,int>;
constexpr int MX=30;
int bit(int j){return 1<<j;}
int lo(int v){return __builtin_ctz(v);}
Vec canon(const Vec& U){
 int m=int(U.size());
 Vec A(m),B=U;
 for(int s:{1,-1})for(int i=0;i<m;i++){
    for(int t=0;t<m;t++) A[t]=(s*(U[(i+s*t+m)%m]-i)+m)%m;
    B=min(B,A);
 }
 return B;
}
set<Vec> extend(const set<Vec>& T){
 set<Vec> ans;
 for(auto& X:T)for(int a=0;a<int(X.size());a++){
    auto shift=[a](int t){return t+(t>=a)+(t>a);};
    Vec U(X.size()+2);
    U[a]=a+2; U[a+2]=a;
    for(int i=0;i<int(X.size());i++)U[shift(i)]=shift(X[i]);
    ans.insert(canon(U));
 }
 return ans;
}
struct Instance{
 int n,all,k=0,cap,distance;
 vector<Edge> arcs;
 int d[MX][MX]={},R[MX]={},block[MX]={},sizes[MX]={},types[MX]={};
 Vec alts,valid,first[MX];
 long long tried=0,holes=0,fail=0;
 int show,stop;
 bool dead=false;
 Instance(const Vec& X,int bound,int dist,int show0,int stop0):n(int(X.size())/2),all(bit(2*n)-1),cap(bound),distance(dist),show(show0),stop(stop0){
    for(int i=0;i<2*n;i++)if(i<X[i])arcs.emplace_back(i,X[i]);
    for(int i=0;i<n;i++){
        auto [a,b]=arcs[i]; vector<Edge> order;
        for(int j=0;j<n;j++){
            auto [c,e]=arcs[j];
            bool left=a<c&&c<b,right=a<e&&e<b;
            d[i][j]=i==j?0:(left!=right?1:MX);
            if(left!=right)order.emplace_back(left?c:e,j);
        }
        sort(order.begin(),order.end());
        for(int j=2;j<int(order.size());j++){
            int u=order[j-2].second,v=order[j].second;
            R[u]|=bit(v);R[v]|=bit(u);
        }
    }
    for(int h=0;h<n;h++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)d[i][j]=min(d[i][j],d[i][h]+d[h][j]);
    for(int i=0;i<n;i++) for(int j=0;j<n;j++)if(d[i][j]<=distance)R[i]|=bit(j);
    #ifndef ULTRA_FAST
    for(int s=0;s<2*n;s++)extendAlt(bit(s),s,s);
    #endif
    sort(alts.begin(),alts.end());
 }
 void extendAlt(int mask,int b,int e){
    if((e-b)%2)alts.push_back(mask);
    for(int a=e+1;a<2*n;a+=2)extendAlt(mask+bit(a),b,a);
 }
 bool exact(int mask){
    if(!mask)return true;
    for(int x:first[lo(mask)])if((mask&x)==x&&exact(mask^x))return true;
    return false;
 }
 void print(int witness){
    cout<<(witness?"zero":"hole")<<" n="<<n<<" labels="<<witness<<" arcs";
    for(auto [a,b]:arcs)cout<<" "<<a<<","<<b;
    cout<<" types";for(int i=0;i<2*n;i++)cout<<" "<<types[i];
    cout<<" real";for(int a:valid)cout<<" "<<a;
    cout<<endl;
 }
 void check(){
    tried++;
    valid.clear();
    for(int i=0;i<2*n;i++)first[i].clear();
    for(int a:alts){
        int t=0,x=a;
        for(;x;x&=x-1){
            int b=bit(types[lo(x)]);
            if(t&b)break;
            t|=b;
        }
        if(x||((t^(t>>1))&0x55555555))continue;
        first[lo(a)].push_back(a);
        valid.push_back(a);
    }
    if(exact(all))return;
    holes++;
    int basis[MX]={};
    for(int v:valid)while(v){
        int i=lo(v);
        if(!basis[i]){basis[i]=v;break;}
        v^=basis[i];
    }
    int v=all;
    for(;v;){
       int i=lo(v);
       if(!basis[i])break;
       v^=basis[i];
    }
    if(!v){ if(show>0)print(0),show--;return;}
    int witness=bit(lo(v));
    for(int i=2*n-1;i>=0;i--)if(basis[i]&&__builtin_parity(witness&basis[i]))witness^=bit(i);
    print(witness); fail++;
    if(stop)dead=true;
 }
 void dfs(int i){
    if(dead)return;
    if(i==n){
        if(k<=n-2)check();
        return;
    }
    auto [a,b]=arcs[i];
    for(int j=0;j<=k;j++)if(sizes[j]<cap&&!(block[j]&R[i])){
        bool fresh=j==k;
        k+=fresh;sizes[j]++;block[j]|=bit(i);
        for(int o=0;o<2-fresh;o++){
            types[a]=2*j+o;types[b]=2*j+1-o;
            dfs(i+1);
        }
        block[j]^=bit(i);sizes[j]--;k-=fresh;
    }
 }
};
int main(int argc,char**argv){
 int a=atoi(argv[1]),b=atoi(argv[2]),cap=atoi(argv[3]),dist=atoi(argv[4]),sh=atoi(argv[5]),stop=atoi(argv[6]);
 set<Vec> T={{1,0}};
 for(int n=2;n<=b;n++){
    T=extend(T);
    if(n<a)continue;
    long long cnt=0,holes=0,fail=0;
    for(auto& X:T){
        Instance I(X,cap,dist,sh,stop);
        I.dfs(0);
        sh=I.show;
        cnt+=I.tried;holes+=I.holes;fail+=I.fail;
        if(I.dead)break;
    }
    cerr<<"n "<<n<<" trees "<<T.size()<<" tested "<<cnt<<" holes "<<holes<<" zero "<<fail<<endl;
    if(fail&&stop)break;
 }
 return 0;
}
