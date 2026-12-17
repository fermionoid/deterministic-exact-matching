// Mod 3 exact labelling search for fixed H,F,X.
#include <array>
#include <algorithm>
#include <random>
#include <iostream>
#include <cassert>
#include <vector>
#include <numeric>
#include <cstdlib>
using namespace std;
using U=uint64_t;
U bit(int v){return U(1)<<v;}
int idx(U x){return __builtin_ctzll(x);}
int wt(U x){return __builtin_popcountll(x);}
const int W=62;
struct Z{
    U a,b;
    Z operator-()const{return {b,a};}
    Z operator-(const Z&v)const{
        U x=a|b,y=v.a|v.b;
        return {(a&~y)|(v.b&~x)|(b&v.a),(b&~y)|(v.a&~x)|(a&v.b)};
    }
    U mask()const{return (a|b)&(bit(W)-1);}
};
struct Lin{
    Z basis[W],val[W];
    Z red(Z z)const{
        while(z.mask()){
            int i=idx(z.mask());
            if(!basis[i].a)break;
            z=z-((z.b&bit(i))?-basis[i]:basis[i]);
        }
        return z;
    }
    bool add(Z z){
        z=red(z);
        if(!z.mask())return !(z.a|z.b);
        int i=idx(z.mask());
        basis[i]=(z.a&bit(i))?z:-z;
        return true;
    }
    void solve(int n,int *vals){
        U plus=0,minus=0;
        for(int i=n-1;i>=0;i--){
            if(basis[i].a){
                Z z=basis[i];
                int s=wt(z.a&plus)+wt(z.b&minus)-wt(z.a&minus)-wt(z.b&plus);
                s+=int((z.a>>W)&1)-int((z.b>>W)&1);
                vals[i]=(300-s)%3;
            }else vals[i]=0;
            if(vals[i]==1)plus|=bit(i);
            if(vals[i]==2)minus|=bit(i);
        }
    }
};
struct Path{U edges,support;};
int r,t,n;
using E=pair<int,int>;
vector<E> graph,adj[64];
vector<Path> paths;
vector<U> cycles;
int minhit=3;
int ans[64];
int cap=4000;
long long calls;
void go(int start,int u,U seen,U edges){
    for(auto [v,e]:adj[u]){
        if(v>=2*r){
            if(start>=2*r&&v>start)paths.push_back({edges|bit(e),seen|bit(v-r)});
        }else if(v==start){
            cycles.push_back(edges|bit(e));
        }else if((start>=2*r||v/2>start/2)&&!(seen&bit(v/2))){
            go(start,v^1,seen|bit(v/2),edges|bit(e));
        }
        if(paths.size()+cycles.size()>cap)return;
    }
}
bool covered(const vector<int>&active,int k,U start){
    if(active.empty())return true;
    if(!k)return false;
    U I=(bit(r+t)-1);
    for(int j:active)I&=paths[j].support;
    if(I)return true;
    if(k==1)return false;
    for(U a=start;a;a&=a-1){
        U b=a&-a;
        if(k==2){
            U common=bit(r+t)-1;
            for(int j:active)if(!(paths[j].support&b)){
                common&=paths[j].support;
                if(!common)break;
            }
            if(common)return true;
        }else{
            vector<int> rem;
            for(int j:active)if(!(paths[j].support&b))rem.push_back(j);
            if(rem.empty()||covered(rem,k-1,paths[rem[0]].support))return true;
        }
    }
    return false;
}
bool dfs(Lin &eq){
    ++calls;
    vector<int> maybe,ones;
    int key=-1;
    for(int j=0;j<(int)paths.size();j++){
        Z w=eq.red({paths[j].edges,0});
        if(w.mask()){
            if(key<0)key=j;
            maybe.push_back(j);
        }else{
            if(w.b)return false;
            if(w.a){ones.push_back(j);maybe.push_back(j);}
        }
    }
    if(maybe.empty()||covered(maybe,minhit-1,paths[maybe[0]].support))return false;
    for(int j:ones){
        for(int k:maybe)if(!(paths[k].support&paths[j].support)){
            if(!eq.add({paths[k].edges,0}))return false;
            return dfs(eq);
        }
    }
    if(key<0){eq.solve(graph.size(),ans);return true;}
    for(int label:{1,0}){
        Lin ext=eq;
        if(ext.add({paths[key].edges,U(label)<<W})&&dfs(ext))return true;
    }
    return false;
}
int solve(){
    assert(graph.size()<=W);
    for(int i=0;i<2*r+t;i++)adj[i].clear();
    for(int i=0;i<(int)graph.size();i++){
        auto [u,v]=graph[i];adj[u].emplace_back(v,i);adj[v].emplace_back(u,i);
    }
    paths.clear();cycles.clear();
    for(int i=0;i<r;i++){
        go(2*i,2*i+1,bit(i),0);if(paths.size()+cycles.size()>cap)return 0;
    }
    for(int j=0;j<t;j++){
        int x=2*r+j;
        go(x,x,bit(r+j),0);if(paths.size()+cycles.size()>cap)return 0;
    }
    sort(paths.begin(),paths.end(),[](auto a,auto b){return wt(a.support)<wt(b.support);});
    vector<int> avail(paths.size());
    iota(avail.begin(),avail.end(),0);
    if(paths.empty()||covered(avail,minhit-1,paths[0].support))return 1;
    Lin eq={};
    for(U c:cycles)if(!eq.add({c,0}))abort();
    if(!dfs(eq))return 2;
    cout<<"r,t "<<r<<" "<<t<<" paths "<<paths.size()<<" cycles "<<cycles.size()<<endl;
    for(int j=0;j<(int)graph.size();j++){
        auto [u,v]=graph[j];
        cout<<u<<","<<v<<","<<ans[j]<<" ";
    }
    cout<<endl;
    return 3;
}
#ifndef CORE239
int main(int argc,char**argv){
    if(argc<5)return 1;
    minhit=atoi(argv[1]);t=atoi(argv[2]);int iters=atoi(argv[3]),mode=atoi(argv[4]);
    mt19937 randu(239+mode*29+t);
    for(r=2;r<=10;r++){
        array<int,4> ct={};
        vector<E> V;
        for(int i=0;i<2*r;i++)for(int j=i+1;j<2*r+t;j++)if(i/2!=j/2)V.emplace_back(i,j);
        for(int j=0;j<iters;j++){
            graph.clear();
            if(mode==0){
                shuffle(V.begin(),V.end(),randu);
                int n=min<int>(V.size(),r+t+randu()%(r+t+4));
                graph.assign(V.begin(),V.begin()+n);
            }else{
                for(int i=0;i<2*r;i++){
                    for(int j=i+1;j<2*r;j++)
                        if(i/2!=j/2 && (mode!=1||!(j%2)) && randu()%(2*r)<uint32_t(mode==1?4:2))graph.emplace_back(i,j);
                }
                for(int x=0;x<t;x++){
                    vector<int> q(2*r);
                    iota(q.begin(),q.end(),0);
                    shuffle(q.begin(),q.end(),randu);
                    int d=min(2*r,1+(int)(randu()%3));
                    for(int i=0;i<d;i++)graph.emplace_back(q[i],2*r+x);
                }
            }
            if(graph.size()>W){--j;continue;}
            int v=solve();ct[v]++;
            if(v==3)return 0;
        }
        cerr<<"r="<<r<<" t="<<t<<" mode="<<mode<<" states="<<calls<<" skipped="<<ct[0]<<" cover="<<ct[1]<<" searched="<<ct[2]<<endl;
    }
}

#endif
