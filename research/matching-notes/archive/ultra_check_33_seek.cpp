// Fixed X and Y, identify contexts preserving either of two specified cyclic subintervals.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cmath>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using M=uint64_t;
constexpr int B=12;
mt19937 gen(3317);
int rn(int n){return gen()%n;}
int n,N,d,L,extras;
bool tri,pin2;
struct Edge {int a,b;};
struct PM { M rest; int base,tag; };
struct Price {
    array<int,63> c;
    M p;
    int weight(M m)const{
        int r=0;while(m){r+=c[__builtin_ctzll(m)];m&=m-1;}return r;
    }
};
using Val=pair<int,M>;
struct Row{int rem;M kept;};
struct Search {
    vector<Edge> E;
    vector<int> adj[22];
    vector<PM> constraints[63];
    vector<Row> check;
    vector<Val> memo;
    vector<int> seen;
    int epoch=0,init;
    int xmin;
    void add(int i,int j){
        adj[i].push_back(E.size());adj[j].push_back(E.size());E.push_back({i,j});
    }
    int vertices(int j){return (1<<E[j].a)|(1<<E[j].b);}
    void list(int V,M edges){
        if(!V){
            M rest=edges>>init<<init;
            int y=__builtin_popcountll((edges>>n)&((1ULL<<n)-1));
            int p=(edges>>(2*n-1))&1;
            while(rest){
                int id=__builtin_ctzll(rest);
                constraints[id].push_back({(edges>>init<<init)^(1ULL<<id),B*y,p});
                rest&=rest-1;
            }
            return;
        }
        int x=__builtin_ctz(V);
        for(int j:adj[x]){
            int R=vertices(j);
            if((V&R)==R)list(V^R,edges|(1ULL<<j));
        }
    }
    Search():memo(1<<N),seen(1<<N){
        for(int i=0;i<n;i++)add(2*i,2*i+1);
        for(int i=0;i<n;i++)add(2*i+1,(2*i+2)%(2*n));
        for(int i=2*n;i<N;i+=2)add(i,i+1);
        init=E.size();
        vector<pair<int,int>> cand;
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
            bool allowed=true;
            for(auto e:E)if((e.a==i&&e.b==j)||(e.a==j&&e.b==i))allowed=false;
            if(allowed)cand.push_back({i,j});
        }
        shuffle(cand.begin(),cand.end(),gen);
        if(rn(2))stable_sort(cand.begin(),cand.end(),[](auto a,auto b){return (a.first+a.second)%2<(b.first+b.second)%2;});
        for(int i=0;i<min((int)cand.size(),L);i++)add(cand[i].first,cand[i].second);
        int V=(1<<N)-1;
        list(V,0);
        for(int t=0;t<(tri?3:2);t++){
            int a=t?d:0;
            int b=t?n:d;
            if(tri){a=t*n/3;b=(t+1)*n/3;}
            M target=0;int used=0;
            for(int i=a;i<=b;i++){target|=1ULL<<(n+i%n);used|=vertices(n+i%n);}
            for(int f=0;f<(int)E.size();f++){
                int R=vertices(f);
                if((used&R)&&!(target>>f&1))continue;
                for(int g=pin2?f+1:f;g<(int)E.size();g++){
                    if(!pin2&&g!=f)break;
                    if(pin2&&((vertices(g)&R)||((used&vertices(g))&&!(target>>g&1))))continue;
                    int vr=R|vertices(g);
                    int free=V&~used&~vr;
                    M kept=target&~(1ULL<<f)&~(1ULL<<g);
                    check.push_back({V^vr,kept});
                    for(int i=0;i<N;i++)if(free>>i&1)
                        for(int j=i+1;j<N;j++)if(free>>j&1){
                            int r=V^vr^(1<<i)^(1<<j);
                            check.push_back({r,kept});
                            if(pin2)for(int h=j+1;h<N;h++)if(free>>h&1)
                                for(int y=h+1;y<N;y++)if(free>>y&1)
                                    check.push_back({r^(1<<h)^(1<<y),kept});
                        }
                }
            }
        }
    }
    void lower(Price&S,int j,int slack){
        int lo=-B*n;
        for(auto H:constraints[j]){
            int parity=__builtin_parityll(S.p&(H.rest|(1ULL<<j)))^H.tag;
            lo=max(lo,B*n*parity-H.base-S.weight(H.rest));
        }
        S.c[j]=lo+slack;
    }
    Val best(int R, const Price &S){
        if(!R)return {0,0};
        if(seen[R]==epoch)return memo[R];
        seen[R]=epoch;
        Val opt={100000000,0};
        int i=__builtin_ctz(R);
        for(int j:adj[i]){
            int Q=vertices(j);
            if((Q&R)!=Q)continue;
            auto z=best(R^Q,S);
            if(z.second||R==Q)opt=min(opt,Val{z.first+S.c[j],z.second|(1ULL<<j)});
        }
        return memo[R]=opt;
    }
    int score(const Price&S){
        ++epoch;
        int total=0;
        for(Row T:check)total+=((best(T.rem,S).second&T.kept)==T.kept);
        return total;
    }
    void print(const Price&S){
        cout<<"instance "<<n<<' '<<N<<' '<<d<<endl;
        for(int i=0;i<(int)E.size();i++)
            cout<<E[i].a<<' '<<E[i].b<<' '<<S.c[i]<<' '<<((S.p>>i)&1)<<endl;
    }
    void seek(int steps,int &record){
        Price S;
        S.c.fill(4*n*B);
        S.p=(((M(gen())<<32)|gen())>>init<<init)|(1ULL<<(2*n-1));
        for(int i=0;i<init;i++)S.c[i]=i>=n&&i<2*n?B:0;
        vector<int> order;
        for(int j=init;j<(int)E.size();j++)order.push_back(j);
        shuffle(order.begin(),order.end(),gen);
        for(int j:order)lower(S,j,rn(2));
        int cur=score(S);
        for(int it=0;it<steps;it++){
            Price T=S;
            int m=rn(3)+1;
            for(int j=0;j<m;j++){
                int e=order[rn(order.size())];
                if(rn(4)==0)T.p^=1ULL<<e;
                if(rn(5)==0)T.c[e]+=n*B+rn(n*B);
                else lower(T,e,rn(4));
            }
            if(!rn(30)){
                shuffle(order.begin(),order.end(),gen);
                for(int i=0;i<(int)order.size()/2;i++)lower(T,order[i],rn(2));
            }
            int now=score(T);
            if(now<record){
                record=now;
                for(int i:order)for(auto H:constraints[i])
                    assert(H.base+T.weight(H.rest)+T.c[i]>=B*n*(H.tag^__builtin_parityll(T.p&(H.rest|(1ULL<<i)))));
                if(!now){print(T);exit(0);}
                if(now<=2 && getenv("SEE_EXAMPLE")){
                    print(T);
                    for(Row R:check)if((best(R.rem,T).second&R.kept)==R.kept)
                        cout<<"rem "<<R.rem<<" kept "<<R.kept<<" M "<<best(R.rem,T).second<<endl;
                }
            }
            double temp=0.2+0.07*check.size()*(1.0-it%500/500.);
            if(now<=cur||gen()/double(gen.max())<exp((cur-now)/temp)){S=T;cur=now;}
        }
    }
};
int main(int argc,char**argv){
    if(argc!=7)return 1;
    tri=getenv("TRIPLE")!=nullptr;pin2=getenv("TWO_PINS")!=nullptr;
    n=atoi(argv[1]);extras=atoi(argv[2]);N=2*n+2*extras;
    d=atoi(argv[3]);L=atoi(argv[4]);int restarts=atoi(argv[5]),steps=atoi(argv[6]);
    assert(N<=20&&n*2+extras+L<=63&&d>=1&&d<n);
    int rec=100000;
    for(int j=0;j<restarts;j++){
        Search G;G.seek(steps,rec);
    }
    cout<<n<<" on "<<N<<" d="<<d<<" min contexts "<<rec<<endl;
}
