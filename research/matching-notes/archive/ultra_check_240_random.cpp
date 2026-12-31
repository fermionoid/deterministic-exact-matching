#include "ultra_check_240_rank.hpp"
#include "ultra_check_240_prune.hpp"
int solve(){
    cap=250;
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
    if(!derive(eq)||!splitdfs(eq))return 2;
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
        cerr<<"r="<<r<<" t="<<t<<" mode="<<mode<<" states="<<calls<<" plucker="<<tried<<" fail="<<nonrank<<" examined="<<visits<<" pairs="<<pairs<<" skipped="<<ct[0]<<" cover="<<ct[1]<<" searched="<<ct[2]<<endl;
    }
}

#endif
