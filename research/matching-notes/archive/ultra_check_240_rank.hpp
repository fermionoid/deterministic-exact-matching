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
#include <map>
long long tried=0,nonrank=0,pairs=0;
int status(U z,const Lin&eq){
    Z c=eq.red({z,0});
    if(c.mask())return -1;
    return c.a?1:c.b?2:0;
}
// F variables may be set to 1. For fixed terminal set and for each
// monomial in non-F variables, every multiplicity on F is forced by degree.
struct Term{U edges; int s;};
vector<Term> terms[64][64];
int signof(U x){
    int n=1;
    while(x){
        auto [a,b]=graph[idx(x)];x&=x-1;
        if(a>b)swap(a,b);
        for(U y=x;y;y&=y-1){
            auto [c,d]=graph[idx(y)];
            if((a<c&&c<b)!=(a<d&&d<b))n=-n;
        }
    }
    return n;
}
void addcycles(int a,int b,U x,U seen,int sign,int start){
    terms[a][b].push_back({x,sign*signof(x)});
    for(int i=start;i<(int)cycles.size();i++){
        U y=cycles[i],v=0;
        for(U c=y;c;c&=c-1){
            auto [p,q]=graph[idx(c)];v|=bit(p/2)|bit(q/2);
        }
        if(!(seen&v))addcycles(a,b,x|y,seen|v,sign,i+1);
    }
}
bool plucker(const Lin&eq){
    ++tried;
    for(int i=0;i<t;i++)for(int j=i+1;j<t;j++)terms[i][j].clear();
    for(auto p:paths){
        int s=status(p.edges,eq);assert(s>=0);
        if(!s)continue;
        U y=p.support>>r;
        addcycles(idx(y),idx(y&(y-1)),p.edges,p.support,s==1?1:-1,0);
    }
    for(int i=0;i<t;i++)for(int j=i+1;j<t;j++)
    for(int k=j+1;k<t;k++)for(int l=k+1;l<t;l++){
        map<pair<U,U>,long long> coeff;
        auto mul=[&](int x,int y,int z,int h,int s){
            for(auto a:terms[x][y])for(auto b:terms[z][h]){
                ++pairs;
                coeff[{a.edges|b.edges,a.edges&b.edges}]+=s*a.s*b.s;
            }
        };
        mul(i,j,k,l,1);mul(i,k,j,l,-1);mul(i,l,j,k,1);
        for(auto e:coeff)if(e.second){++nonrank;return false;}
    }
    return true;
}
bool dfs(Lin &eq){
    ++calls;
    vector<int> maybe,ones;
    int key=-1;
    for(int j=0;j<(int)paths.size();j++){
        int s=status(paths[j].edges,eq);
        if(s<0){
            if(key<0)key=j;
            maybe.push_back(j);
        }else if(s>0){ones.push_back(j);maybe.push_back(j);}
    }
    if(maybe.empty()||covered(maybe,minhit-1,paths[maybe[0]].support))return false;
    for(int j:ones)for(int k:maybe)if(!(paths[k].support&paths[j].support)){
            if(!eq.add({paths[k].edges,0}))return false;
            return dfs(eq);
    }
    if(key<0){
        if(!plucker(eq))return false;
        eq.solve(graph.size(),ans);return true;
    }
    for(int label:{1,2,0}){
        Lin ext=eq;
        if(ext.add(label==2?Z{paths[key].edges|bit(W),0}:Z{paths[key].edges,U(label)<<W})&&dfs(ext))return true;
    }
    return false;
}
