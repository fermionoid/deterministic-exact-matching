// Search over Z/3 up to 62 edges, absence of a certificate of size 2.
#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <unordered_map>
#include <set>
#include <cassert>
using namespace std;
using U=unsigned long long;
int idx(U b){return __builtin_ctzll(b);}
U bit(int x){return 1ULL<<x;}
int wt(U b){return __builtin_popcountll(b);}
struct W{
    U a,b;
    W operator-()const{return {b,a};}
    W operator-(const W&t)const{
        U x=a|b,y=t.a|t.b;
        return {(a&~y)|(t.b&~x)|(b&t.a),(b&~y)|(t.a&~x)|(a&t.b)};
    }
    bool operator==(const W&w)const{return a==w.a&&b==w.b;}
    U any()const{return a|b;}
    int val()const{return (a&1)+2*(b&1);}
    W clear(U t,W w)const{if(a&t)return *this-w;if(b&t)return *this-(-w);return *this;}
};
using E=pair<int,int>;
vector<U> mats;
vector<int> pins[63][63];
int used[63][63],version;
U adj[63];
int en[63][63];
const int lim=3000;
void go(U v,U e){
    if(!v){mats.push_back(e);return;}
    int i=idx(v);
    v^=bit(i);
    for(U a=v&adj[i];a&&mats.size()<=lim;a&=a-1){
        int j=idx(a);
        go(v^bit(j),e|bit(en[i][j]));
    }
}
vector<vector<int>*> hints;
vector<int> order;
bool dfs(const vector<W>&a,vector<int>&vals){
    U t=0;
    int best=10000,p=-1;
    for(int i=0;i<(int)a.size();i++){
        W v=a[i];
        U mask=v.any()&~1ULL;
        if(!mask){if(v.val()==2)return false;continue;}
        int w=wt(mask);
        if(w<best){p=i;best=w;t=mask;}
    }
    for(auto g:hints){
        W v=a[(*g)[0]];
        bool ok=false;
        for(int j:*g)if(!(a[j]==v)){ok=true;break;}
        if(!ok)return false;
    }
    if(!t){for(auto v:a)vals.push_back(v.val());return true;}
    t&=-t;
    vector<W>b(a.size());
    for(int y=0;y<2;y++){
        W u=a[p]-W{(U)y,0};
        if(u.b&t)u=-u;
        for(int i=0;i<(int)a.size();i++)b[i]=a[i].clear(t,u);
        if(dfs(b,vals))return true;
    }
    return false;
}
int search(int n,vector<E> edges){
    ++version;
    assert(n<63&&edges.size()<=62);
    fill(adj,adj+n,0);
    int m=0;
    for(auto [i,j]:edges){
        assert(i!=j&&!(adj[i]&bit(j)));
        adj[i]|=bit(j);adj[j]|=bit(i);en[i][j]=en[j][i]=++m;
    }
    mats.clear();
    go(bit(n)-1,0);
    int z=mats.size();
    if(z<2||z>lim)return 0;
    hints.clear();
    for(int k=0;k<z;k++){
        for(U b=mats[k];b;b&=b-1){
            int i=idx(b);
            for(U c=b&(b-1);c;c&=c-1){
                int j=idx(c);
                auto &g=pins[i][j];
                if(used[i][j]!=version){used[i][j]=version;g.clear();hints.push_back(&g);}
                g.push_back(k);
            }
        }
    }
    for(auto g:hints)if(g->size()<2)return 1;
    vector<W> basis(m+1);
    auto add=[&](W w){
        while(w.any()){
            int i=idx(w.any());
            if(w.b&bit(i))w=-w;
            if(!basis[i].any()){basis[i]=w;return;}
            w=w-basis[i];
        }
    };
    add({mats[0],0});
    // Add all flippable four-cycle equations. Find swaps by inspecting
    // each pair of edges in the graph, irrespective of PM incidence.
    for(int i=1;i<=m;i++)for(int j=i+1;j<=m;j++)if(used[i][j]==version){
        auto [x,y]=edges[i-1];auto [u,v]=edges[j-1];
        for(int l=0;l<2;l++){
            if((adj[x]&bit(u))&&(adj[y]&bit(v)))add({bit(i)|bit(j),bit(en[x][u])|bit(en[y][v])});
            swap(u,v);
        }
    }
    for(auto g:hints)if(g->size()==2){
        W w=W{mats[g->at(0)],0}-W{mats[g->at(1)],0};
        // values forced opposite, f1+f2=1
        W r=W{mats[g->at(0)],0}-W{0,mats[g->at(1)]};
        add(r-W{1,0});
    }
    // If affine constraints involved the constant bit, do not pivot
    // there. Re-echelonize the independent equations in descending order.
    vector<W> piv(m+1);
    for(W u:basis)while(u.any()){
        int i=63-__builtin_clzll(u.any());
        if(!i)return 2;
        if(u.b&bit(i))u=-u;
        if(!piv[i].any()){piv[i]=u;break;}
        u=u-piv[i];
    }
    vector<W> a(z);
    for(int i=0;i<z;i++){
        W u{mats[i],0};
        for(int j=m;j>0;j--)if(piv[j].any())u=u.clear(bit(j),piv[j]);
        a[i]=u;
    }
    sort(hints.begin(),hints.end(),[](auto a,auto b){return a->size()<b->size();});
    vector<int> vals;
    if(!dfs(a,vals))return 3;
    vector<W> model(m+1);
    for(int i=0;i<z;i++){
        W w{mats[i],(U)vals[i]};
        while(w.any()){
            int j=63-__builtin_clzll(w.any());
            assert(j);
            if(w.b&bit(j))w=-w;
            if(!model[j].any()){model[j]=w;break;}
            w=w-model[j];
        }
    }
    for(int i=1;i<=m;i++){
        W u{bit(i),0};
        for(int j=i;j>=1;j--)if(model[j].any())u=u.clear(bit(j),model[j]);
        cout<<edges[i-1].first<<","<<edges[i-1].second<<","<<u.val()<<" ";
    }
    cout<<"\nYES n="<<n<<" m="<<m<<" PM="<<z<<endl;
    return 4;
}
int main(int argc,char**argv){
    int type=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),iters=atoi(argv[4]);
    mt19937 rd(237+type);
    for(int n=lo;n<=hi;n+=2){
        int ct[5]={};
        for(int j=0;j<iters;j++){
            vector<E> edges;
            for(int i=0;i<n;i++)edges.emplace_back(i,(i+1)%n);
            vector<int> v(n);iota(v.begin(),v.end(),0);
            int add=(type>=2?rd()%(n/2+1):0);
            for(int k=0;k<2;k++){
                int z=k?add:n/2;if(!z)continue;
                bool ok=false;
                while(!ok){
                    if(type%2==0)shuffle(v.begin(),v.end(),rd);
                    else{
                        iota(v.begin(),v.end(),0);
                        for(int i=0;i<n/2;i++)swap(v[2*i],v[2*(rd()%(n/2-i)+i)]);
                    }
                    ok=true;
                    for(int t=0;t<z;t++){
                        int a=v[2*t],b=v[2*t+1];
                        if(abs(a-b)==1||abs(a-b)==n-1){ok=false;break;}
                        if(k)for(auto [x,y]:edges)if((x==a&&y==b)||(x==b&&y==a))ok=false;
                    }
                }
                for(int t=0;t<z;t++)edges.emplace_back(v[2*t],v[2*t+1]);
            }
            int r=search(n,edges);ct[r]++;
            if(r==4)return 0;
        }
        cerr<<"n="<<n;for(auto x:ct)cerr<<" "<<x;cerr<<endl;
    }
}
