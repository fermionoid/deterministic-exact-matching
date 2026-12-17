// Complete pricing of each single-source flow, and checked integral dual cuts.
#include "ultra_check_172_core.h"
using ll=long long;
using LD=long double;
using V=vector<ll>;
struct Arc {int mask;unsigned used;};
struct Oracle{
    Game*g;
    int v,dir,n,m,k;
    vector<vector<pair<int,vector<Arc>>>> graph;
    vector<V> cache;
    Oracle(Game&G,int t):g(&G),v(t/2),dir(t%2),n(G.n),m(G.m),k(G.k){}
    void add(vector<Arc>&r,int old,int used,unsigned a){
        if(!old){r.push_back({used,a});return;}
        int u=__builtin_ctz(old);old^=1<<u;
        int y=(u+(dir?n-1:1))%n;
        if(!(used>>y&1))add(r,old,used|(1<<y),a);
        for(auto [w,i]:g->out[dir][u])if(!(used>>w&1))add(r,old,used|(1<<w),a|(1u<<i));
    }
    bool build(){
        vector<int> reached{1<<v};
        graph.resize(n);
        vector<int>mark(1<<n,-1);
        for(int t=0;t<n;t++){
            vector<int>next;
            for(int mask:reached){
                graph[t].push_back({mask,{}});
                auto &rows=graph[t].back().second;
                add(rows,mask,(t+1==k?0:1<<v),0);
                for(auto e:rows)if(mark[e.mask]!=t){
                    mark[e.mask]=t;next.push_back(e.mask);
                }
            }
            if(next.empty())return false;
            reached.swap(next);
        }
        assert(reached.size()==1&&reached[0]==(1<<n)-1);
        return true;
    }
    pair<ll,V> price(const V&f){
        const ll neg=-(1ll<<60);
        vector<ll> best(1<<n,neg),next;
        vector<pair<int,unsigned>> parent((n+1)<<n);
        best[1<<v]=0;
        for(int t=0;t<n;t++){
            next.assign(1<<n,neg);
            for(auto&[mask,L]:graph[t]){
                for(auto [z,a]:L){
                    ll val=best[mask];
                    for(unsigned b=a;b;b&=b-1)val+=f[__builtin_ctz(b)];
                    if(next[z]<val) {
                        next[z]=val;
                        parent[((t+1)<<n)+z]={mask,a};
                    }
                }
            }
            best.swap(next);
        }
        V cnt(m);int mask=(1<<n)-1;
        for(int t=n;t>0;t--){
            auto [x,a]=parent[(t<<n)+mask];
            for(;a;a&=a-1)cnt[__builtin_ctz(a)]++;
            mask=x;
        }
        assert(mask==1<<v);
        return {best.back(),cnt};
    }
};
struct Cut {V f;ll h;int who;};
// Returned codes: 0 integral separator, 1 mixture candidate, -1 inconclusive.
int run(Game&g){
    const int n=g.n,m=g.m;
    vector<Oracle> groups;
    for(int t=0;t<2*n;t++)groups.emplace_back(g,t);
    vector<LD>x(m,0);
    vector<Cut> cuts;
    for(int i=0;i<m;i++){V f(m);f[i]=1;cuts.push_back({f,1,-1});}
    for(int it=0;it<130;it++){
        int fresh=0;
        for(int t=0;t<2*n;t++){
            Oracle&o=groups[t];
            if(o.graph.empty()){
                if(!o.build())return 0;
                V ini(m,-1);o.cache.push_back(o.price(ini).second);
            }
            for(int step=0;step<160;step++){
                if(step==159)return -1;
                Feas lp(m+1);lp.b[0]=1;
                for(int j=0;j<m;j++)lp.b[j+1]=x[j];
                for(auto&c:o.cache){
                    lp.a.emplace_back();lp.a.back().emplace_back(0,1);
                    for(int j=0;j<m;j++)if(c[j]) lp.a.back().emplace_back(j+1,c[j]);
                }
                int s=lp.solve();
                if(s<0)return -1;
                if(s)break;
                V f(m);
                LD norm=0;
                for(int j=0;j<m;j++)norm=max(norm,abs(lp.dual[j+1]));
                if(norm<1e-14L)return -1;
                for(int j=0;j<m;j++)f[j]=llroundl(lp.dual[j+1]/norm*10000000.L);
                ll div=0;for(auto z:f)div=gcd(div,abs(z));
                for(auto&z:f)z/=div;
                auto [h,c]=o.price(f);
                LD val=0;for(int j=0;j<m;j++)val+=f[j]*x[j];
                if(val>h+1e-9L){
                    cuts.push_back({f,h,t});fresh++;break;
                }
                if(find(o.cache.begin(),o.cache.end(),c)!=o.cache.end())return -1;
                o.cache.push_back(c);
            }
            if(fresh>=5)break;
        }
        if(!fresh){
            cout<<"CAND n="<<n<<" k="<<g.k<<" arcs";for(auto [a,b]:g.e)cout<<" "<<a<<"-"<<b;
            cout<<"\nx";for(auto z:x)cout<<" "<<setprecision(15)<<z;cout<<endl;return 1;
        }
        int h=cuts.size();
        Feas lp(h);
        lp.a.resize(m+h);vector<ll>scale(h);
        for(int i=0;i<h;i++){
            auto&c=cuts[i];
            ll a=1;for(auto z:c.f)a=max(a,abs(z));
            scale[i]=c.h<0?-a:a;
            lp.b[i]=(LD)c.h/scale[i];
            for(int j=0;j<m;j++)if(c.f[j])lp.a[j].emplace_back(i,(LD)c.f[j]/scale[i]);
            lp.a[m+i].emplace_back(i,scale[i]>0?1:-1);
        }
        int flag=lp.solve();
        if(flag<0)return -1;
        if(!flag){
            LD norm=0;
            for(int i=0;i<h;i++)norm=max(norm,abs(lp.dual[i]/scale[i]));
            if(norm<1e-14L)return -1;
            // Integer-only recheck. Reject only if the displayed strict inequality holds.
            for(LD factor:{1e9L,1e15L}){
                vector<__int128> f(m);
                __int128 rhs=0;
                for(int i=0;i<h;i++){
                    ll mult=max(0ll,llroundl(-lp.dual[i]/scale[i]/norm*factor));
                    if(!mult)continue;
                    auto&c=cuts[i];
                    if(c.who>=0)assert(groups[c.who].price(c.f).first==c.h);
                    rhs+=(__int128)c.h*mult;
                    for(int j=0;j<m;j++)f[j]+=(__int128)c.f[j]*mult;
                }
                __int128 lhs=0;
                for(auto z:f)if(z<0)lhs+=z;
                if(lhs>rhs)return 0;
            }
            return -1;
        }
        fill(x.begin(),x.end(),0);
        for(auto [j,a]:lp.sol)if(j<m)x[j]=a;
    }
    return -1;
}
#ifndef ONLY_ORACLE
int main(int argc,char**argv){
    int lo=atoi(argv[1]),hi=atoi(argv[2]),minK=argc>3?atoi(argv[3]):1;
    for(int n=lo;n<=hi;n++){
        vector<int>p(n);iota(p.begin(),p.end(),0);
        int graphs=0,no=0,verified=0,unclear=0;
        do{
            vector<pair<int,int>> e;
            for(int i=1;i<n;i++){
                int v=(p[i]+1)%n;if(v==p[i-1])break;
                e.emplace_back(p[i-1],v);
            }
            if(e.size()!=n-1)continue;
            Game g(n,e);g.pack(0,0,0);graphs++;
            for(int k=minK;k<n;k++)if(!(g.spec>>k&1)){
                g.k=k;no++;
                int a=run(g);
                if(a==1)return 0;
                if(a==0)verified++;
                else {
                    unclear++;
                    if(unclear<=10){cerr<<"unclear n="<<n<<" k="<<k<<" ";for(int j:p)cerr<<j<<",";cerr<<endl;}
                }
            }
        }while(next_permutation(p.begin()+1,p.end()));
        cerr<<"exact n "<<n<<" graphs "<<graphs<<" NO "<<no<<" certified "<<verified<<" unresolved "<<unclear<<endl;
    }
}
#endif

