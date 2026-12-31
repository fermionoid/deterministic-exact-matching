#include <algorithm>
#include <array>
#include <iostream>
#include <cassert>
#include <cstdint>
#include <numeric>
#include <random>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using Set=unordered_set<U>;
struct Game {
    int n,k,m; vector<pair<int,int>> e;vector<vector<pair<int,int>>> out[2];
    vector<U> bit;
    Game(int n_, vector<pair<int,int>> arcs):n(n_),m(arcs.size()),e(arcs){
        out[0].resize(n);out[1].resize(n);
        for(int i=0;i<m;i++){
            auto [x,y]=e[i];
            out[0][x].emplace_back(y,i);
            out[1][y].emplace_back(x,i);
            bit.push_back(1ull<<(3*i));
        }
    }
    // A collection is a partial permutation on a subset.
    unsigned spec=0;
    void pack(int i, unsigned used,int size){
        if(i==n){spec |= 1u<<size;return;}
        if(!(used>>i&1))pack(i+1,used|(1<<i),size);
        int y=(i+1)%n;
        if(!(used>>y&1))pack(i+1,used|(1<<y),size+1);
        for(auto [z,r]:out[0][i])if(!(used>>z&1))pack(i+1,used|(1<<z),size+1);
    }
    int dir,v,cap; Set result,seen[22];
    void move(int t,int mask,int nxt,U cnt,int total){
        if(!mask) {
            if(t+1!=k) nxt |= 1<<v;
            go(t+1,nxt,cnt,total);
            return;
        }
        int x=__builtin_ctz(mask);
        mask-=1<<x;
        int y=(x+(dir?n-1:1))%n;
        if(!(nxt>>y&1))move(t,mask,nxt|(1<<y),cnt,total);
        if(total>=cap*k)return;
        for(auto [z,r]:out[dir][x]) if(!(nxt>>z&1)&&((cnt>>(3*r))&7)<cap)
            move(t,mask,nxt|(1<<z),cnt+bit[r],total+1);
    }
    void go(int t,int mask,U cnt,int total){
        if(t==n){result.insert(cnt);return;}
        if(!seen[t].insert((cnt<<n)|mask).second)return;
        // Include reserved injection vertex at next step from the start.
        move(t,mask,(t+1==k?0:1<<v),cnt,total);
    }
    Set run(int dir_,int v_,int cap_=2){
        dir=dir_;v=v_;cap=cap_;
        result.clear();
        for(int t=0;t<n;t++)seen[t].clear();
        go(0,1<<v,0,0);
        return result;
    }
    // d times a common circulation given extra-arc counts
    vector<int> common(U w,int d){
        vector<int> imbalance(n),count(n);
        int mass=d*k;
        for(int i=0;i<m;i++){
            auto [u,v]=e[i]; int x=(w>>(3*i))&7;
            if(x>d)return {};
            mass-=x;imbalance[u]-=x;imbalance[v]+=x;count[u]+=x;
        }
        int pref=0;vector<int>a;
        for(int x:imbalance){pref+=x;a.push_back(pref);mass-=pref;}
        if(mass%n)return {};
        for(int i=0;i<n;i++){a[i]+=mass/n;if(a[i]<0||a[i]+count[i]>d)return {};}
        return a;
    }
    bool hit(bool debug=false){
        vector<Set> F;
        for(int v=0;v<n;v++)for(int dir=0;dir<=1;dir++){
            auto S=run(dir,v);
            if(debug) cerr<<" "<<S.size();
            if(!S.size())return false;
            F.push_back(moveSet(S));
        }
        if(debug)cerr<<endl;
        sort(F.begin(),F.end(),[](auto&a,auto&b){return a.size()<b.size();});
        for(U a:F[0])for(U b:F[0]){
            if(a>b)continue;
            auto y=common(a+b,2);if(!y.size())continue;
            bool ok=true;
            for(int j=1;j<F.size()&&ok;j++){
                bool row=false;
                for(auto t:F[j])if(F[j].count(a+b-t)){row=true;break;}
                if(!row)ok=false;
            }
            if(ok){
                cout<<"HIT n "<<n<<" k "<<k<<" extras";
                for(auto [u,v]:e)cout<<" "<<u<<"->"<<v;
                cout<<" counts";for(int i=0;i<m;i++)cout<<" "<<(((a+b)>>(3*i))&7);
                cout<<" def";for(int x:y)cout<<" "<<x;
                cout<<endl; return true;
            }
        }
        return false;
    }
    static Set moveSet(Set& s){return std::move(s);}
};
#ifndef NODRIVER
int main(int argc,char**argv){
    int lo=argc>1?atoi(argv[1]):4,hi=argc>2?atoi(argv[2]):9;
    for(int n=lo;n<=hi;n++){
        vector<int>p(n);iota(p.begin(),p.end(),0);
        int graphs=0,nos=0,many=0;
        do{
            vector<pair<int,int>> e;
            for(int i=1;i<n;i++){
                int v=(p[i]+1)%n;if(v==p[i-1])break;
                e.emplace_back(p[i-1],v);
            }
            if(e.size()!=n-1)continue;
            Game g(n,e);
            g.pack(0,0,0);graphs++;
            for(int k=2;k<n;k++)if(!(g.spec>>k&1)){
                nos++;g.k=k;
                if(g.hit(nos<=2)) {
                    cout<<"p";for(int x:p)cout<<" "<<x;cout<<endl;return 0;
                }
            }
        }while(next_permutation(p.begin()+1,p.end()));
        cerr<<"n "<<n<<" graph "<<graphs<<" NO "<<nos<<endl;
    }
}


#endif
