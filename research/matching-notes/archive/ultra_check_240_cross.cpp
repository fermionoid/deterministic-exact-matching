#include "ultra_check_240_rank.hpp"
#include "ultra_check_240_prune.hpp"
int main(){
    mt19937 g(893);
    int tested=0,ok=0,failed=0,cyclic=0,uncut=0;
    for(r=1;r<=5;r++)for(t=4;t<=6;t++)for(int h=0;h<3000;h++){
        graph.clear();
        for(int u=0;u<2*r;u++)for(int v=u+1;v<2*r+t;v++)
            if(u/2!=v/2 && g()%(r+2)<2)graph.emplace_back(u,v);
        if(graph.size()>W)continue;
        for(int i=0;i<2*r+t;i++)adj[i].clear();
        for(int i=0;i<(int)graph.size();i++){
            auto [u,v]=graph[i];adj[u].emplace_back(v,i);adj[v].emplace_back(u,i);
        }
        paths.clear();cycles.clear();
        for(int i=0;i<r;i++)go(2*i,2*i+1,bit(i),0);
        for(int j=0;j<t;j++){int x=2*r+j;go(x,x,bit(r+j),0);}
        if(paths.empty()||paths.size()+cycles.size()>100)continue;
        Lin eq={};
        for(U x:cycles)assert(eq.add({x,0}));
        for(int i=W-1;i>=0;i--)if(i<(int)graph.size()&&!eq.basis[i].a){
            int s=g()%3;
            assert(eq.add(s==2?Z{bit(i)|bit(W),0}:Z{bit(i),U(s)<<W}));
        }
        ++tested;
        cyclic+=!cycles.empty();
        bool q=plucker(eq);
        bool survive=derive(eq);
        if(q){++ok;assert(survive);}
        else if(!survive)++failed;else ++uncut;
    }
    cout<<tested<<" "<<cyclic<<" "<<ok<<" "<<failed<<" "<<uncut<<" "<<pairs<<endl;
}
