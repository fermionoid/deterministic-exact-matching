// Independent adversarial search. X and Y have costs 0 and 10n, with label 1 on the last Y edge.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Mask=uint64_t;
constexpr int L=16, B=10, INF=1000;
mt19937 rnd(32044);
int ri(int n){return rnd()%n;}
int n, extra, minfull=99999, minpairs=99999;
struct Pat { Mask links; int offset,bit; };
struct Arc {int v,c;};
struct State{
    array<int,62> w;
    Mask labels;
    int val(Mask m) const{
        int v=0;
        while(m){v+=w[__builtin_ctzll(m)];m&=m-1;}
        return v;
    }
    int tag(Mask m) const{return __builtin_parityll(labels&m);}
};
struct Trial{
    vector<Arc> adj[2*L];
    vector<pair<int,int>> chords;
    vector<Pat> pm, hole[L][L+1], bound[62];
    int sol=0;
    int k;
    void edge(int i,int j,int c){
        adj[i].push_back({j,c});adj[j].push_back({i,c});
    }
    void generate(int count){
        vector<pair<int,int>> possible;
        for(int i=0;i<2*n;i++){
            edge(i,(i+1)%(2*n), i%2 ? (i==2*n-1?-3:-2):-1);
            for(int j=i+2;j<2*n;j++)if(i||j!=2*n-1)possible.push_back({i,j});
        }
        for(int i=2*n;i<2*(n+extra);i++){
            if(i%2==0)edge(i,i+1,-1);
            for(int j=0;j<i;j++)if(j!=i-1||i%2==0)possible.push_back({j,i});
        }
        shuffle(possible.begin(),possible.end(),rnd);
        if(ri(2))stable_sort(possible.begin(),possible.end(),[](auto a,auto b){
            return (a.first+a.second)%2<(b.first+b.second)%2;});
        k=min<int>(count,possible.size());
        for(int i=0;i<k;i++){
            auto [u,v]=possible[i];chords.push_back({u,v});edge(u,v,i);
        }
        Mask V=(1ULL<<(2*(n+extra)))-1;
        enumM(V,0,0,0,pm);
        for(auto M:pm)for(Mask m=M.links;m;m&=m-1){
            int id=__builtin_ctzll(m);
            bound[id].push_back({M.links^(1ULL<<id),M.offset,M.bit});
        }
        for(int len=2;len<=n;len++)for(int i=0;i<n;i++){
            int j=(i+len-1)%n;
            auto &H=hole[i][len];
            enumM(V^(1ULL<<(2*i))^(1ULL<<(2*j+1)),0,-B*(len-1),int(i+len>n),H);
            shuffle(H.begin(),H.end(),rnd);
            stable_sort(H.begin(),H.end(),[](auto a,auto b){
                return __builtin_popcountll(a.links)<__builtin_popcountll(b.links);});
        }
    }
    void enumM(Mask V,Mask m,int b,int p,vector<Pat>&A){
        if(!V){if(m)A.push_back({m,b,p});return;}
        int u=__builtin_ctzll(V);
        V^=1ULL<<u;
        for(auto [v,c]:adj[u])if(V>>v&1)
            enumM(V^(1ULL<<v),m|(c>=0?1ULL<<c:0),b+(c<=-2?B:0),p^(c==-3),A);
    }
    void minimize(State &S,int e,int jitter=0){
        int low=-3*B*n;
        for(auto M:bound[e]){
            int p=S.tag(M.links)^M.bit^int(S.labels>>e&1);
            int req=B*n*p-M.offset-S.val(M.links);
            if(req>low)low=req;
        }
        S.w[e]=low+jitter;
    }
    int assess(const State&S,int detail=0){
        int f[L]={},g[L]={},nextf[L],nextg[L];
        int cost=0,count=0,direct=0,full=0;
        vector<Mask> arcs;
        Mask mask=(1ULL<<n)-1;
        for(int i=0;i<n;i++){
            f[i]=g[i]=1;arcs.push_back(1ULL<<i);
        }
        for(int l=2;l<=n;l++){
            copy(f,f+n,nextf);copy(g,g+n,nextg);
            for(int i=0;i<n;i++){
                int j=(i+l-1)%n;
                bool good=true,leaf=true;
                for(auto M:hole[i][l]){
                    if(M.offset+S.val(M.links)<0){
                        leaf=false;
                        if(M.bit==S.tag(M.links)){good=false;break;}
                    }
                }
                count+=good;direct+=leaf;
                bool reach=leaf||(good&&f[i]+g[j]>=l);
                if(detail)cerr<<(leaf?'L':(reach?'R':(good?'g':'-')));
                if(reach){
                    nextf[i]=nextg[j]=l;
                    Mask a=((1ULL<<l)-1)<<i;
                    arcs.push_back((a&mask)|(a>>n));
                    cost+=l;
                    full+=l==n;
                }
            }
            if(detail)cerr<<'\n';
            copy(nextf,nextf+n,f);copy(nextg,nextg+n,g);
        }
        int pairs=0;
        for(int i=0;i<(int)arcs.size();i++)if(arcs[i]!=mask)
          for(int j=0;j<i;j++)pairs+=((arcs[i]|arcs[j])==mask);
        // Count only proper pairs here. A full interval already suffices.
        sol=!pairs&&!full;minfull=min(minfull,full);minpairs=min(minpairs,pairs+full);
        if(detail)cerr<<"pair "<<pairs<<" full "<<full<<" direct "<<direct<<" good "<<count<<" cost "<<cost<<'\n';
        return 3*pairs+8*n*full+cost+direct+count;
    }
    void optimize(int steps,int &global){
        State S;
        S.w.fill(INF);S.labels=(Mask(rnd())<<32)|rnd();
        vector<int> order(k);iota(order.begin(),order.end(),0);
        shuffle(order.begin(),order.end(),rnd);
        for(int e:order)minimize(S,e,ri(2));
        int score=assess(S);
        for(int q=0;q<steps;q++){
            State T=S;
            int changes=1+ri(3);
            for(int j=0;j<changes;j++){
                int e=ri(k);
                if(ri(3)==0)T.labels^=(1ULL<<e);
                if(ri(4)==0)T.w[e]+=ri(n*B)+n*B;
                else minimize(T,e,ri(3));
            }
            if(ri(20)==0){
                shuffle(order.begin(),order.end(),rnd);
                for(int j=0;j<k/2;j++)minimize(T,order[j],ri(2));
            }
            int now=assess(T);
            if(sol||now<global){
                for(Pat M:pm)assert(T.val(M.links)+M.offset>=B*n*(T.tag(M.links)^M.bit));
                if(sol){
                    cout<<"candidate "<<n<<'\n';
                    for(int i=0;i<k;i++)cout<<chords[i].first<<' '<<chords[i].second<<' '<<T.w[i]<<' '<<(T.labels>>i&1)<<'\n';
                    assess(T,1);exit(0);
                }
                global=now;
            }
            double temp=(1.-double(q%1000)/1000)*n*n*.4+0.6;
            if(now<=score||double(rnd())/rnd.max()<exp((score-now)/temp)){S=T;score=now;}
        }
    }
};
int main(int argc,char**argv){
    if(argc<5 || argc>6)return 2;
    n=atoi(argv[1]);int reps=atoi(argv[2]);int rounds=atoi(argv[3]);
    int count=atoi(argv[4]);
    extra=argc>5?atoi(argv[5]):0; assert(n+extra<L&&count<62);
    int global=100000;
    for(int j=0;j<reps;j++){
        Trial t;
        t.generate(count);
        t.optimize(rounds,global);
    }
    cout<<"no hit n="<<n<<" extra="<<extra<<" trials="<<reps*rounds<<" minfull="<<minfull<<" min(pairs+full)="<<minpairs<<" best="<<global<<'\n';
}
