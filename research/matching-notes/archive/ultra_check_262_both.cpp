#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cstdint>
using namespace std;
using ll = uint64_t;
struct edge{int u,v,c;};
const int N=41;
int n;
vector<edge> E;
vector<int> D[N]; 
ll used[N][N];
int recCount;
void rec(ll a,int c,ll s,int h){
  if(!a){used[h][c]|=s;recCount++;return;}
  int x=__builtin_ctzll(a);
  a^=1ULL<<x;
  for(int j:D[x]){
      auto e=E[j];
      int y=e.u^e.v^x;
      if(a>>y&1) rec(a^(1ULL<<y),c+e.c,s|1ULL<<j,h);
  }
}
int best=-1;
void check(int V,int mode){
  ll cov=0;
  for(int i=0;i<V;i++)D[i].clear();
  for(int i=0;i<(int)E.size();i++){
    D[E[i].u].push_back(i);D[E[i].v].push_back(i);
  }
  recCount=0;
  for(int x=0;x<V;x++){
    fill(used[x],used[x]+n+1,0);
    if(mode&&x>n)continue;
    rec(((1ULL<<V)-1)^(1ULL<<x),0,0,x);
    if(recCount>20000)return;
    if(any_of(used[x],used[x]+n+1,[](ll s){return s;})){
       cov|=1ULL<<x;
       for(int i:D[x])cov|=1ULL<<(E[i].u^E[i].v^x);
    }
  }
  if(cov+1!=1ULL<<V)return;
  for(int t=1;t<n;t++){
    ll T=0;
    int k=0;
    for(int x=0;x<V;x++)if(used[x][t]){T|=used[x][t];k++;}
    if(k!=2)continue;int sc=n;
    bool ok=true;
    for(int x=0;x<V;x++)if(used[x][t]){
      ll L=0,H=0;
      for(int i=0;i<t;i++)L|=used[x][i];
      for(int i=t+1;i<=n;i++)H|=used[x][i];
      int l=0,r=0;
      for(int i=0;i<t;i++)l+=used[x][i]!=0;
      for(int i=t+1;i<=n;i++)r+=used[x][i]!=0;
      sc=min(sc,min(l,r));
    }
    if(sc>best){
       best=sc;cout<<"min f "<<best<<" ";
       cout<<"n,t,k "<<n<<" "<<t<<" "<<k<<" bip="<<mode<<endl;
       for(auto e:E)cout<<"("<<e.u<<","<<e.v<<","<<e.c<<"),";
       cout<<endl;
       for(int x=0;x<V;x++)if(used[x][t])cout<<x<<" ";
       cout<<endl;
       if(sc>=3)exit(0);
    }
  }
}
int main(int argc,char**argv){
  mt19937 rng(17);
  int bip=atoi(argv[1]);
  for(int it=0;it<350000;it++){
    n=4+rng()%5;
    int m=2*n+1;
    E.clear();
    auto add=[&](int x,int y){
       if(x>y)swap(x,y);
       for(auto e:E)if(e.u==x&&e.v==y)return;
       E.push_back({x,y,int(rng()%2)});
    };
    for(int i=1;i<=n;i++){
       add(i,n+i);
       if(!bip&&rng()%2)add(i,rng()%i);
       else add(n+i,rng()%i);
    }
    int extra=2+rng()%(n+4);
    while(extra--){
       int x=bip?rng()%(n+1):rng()%m;
       int y=bip?n+1+rng()%n:rng()%m;
       if(x!=y)add(x,y);
    }
    shuffle(E.begin(),E.end(),rng);
    check(m,bip);
  }
}
