// For two terms of Pf(H+ij),Pf(H+kl), force one of two linear forms to be 0.
struct Choice {Z a,b;};
vector<Choice> choices;
long long visits=0;
int tok[2][64]; // one non-F edge code per matching and incident vertex
Choice pairtest(Path p,Path q){
    Z orig={p.edges,0},other={q.edges,0};
    if(!(p.support&q.support))return {orig,other};
    for(int j=0;j<2;j++){
        for(U y=j?q.edges:p.edges;y;y&=y-1){
            int k=idx(y);
            auto [a,b]=graph[k];tok[j][a]=tok[j][b]=k+1;
        }
    }
    U ends=p.support>>r;
    auto trace=[&](int v,Z& x){
        int k=0;
        do{
            int e=tok[k][v]-1;
            if(e<0)v^=1;
            else{
                auto [a,b]=graph[e];v^=a^b;
                (k?x.b:x.a)|=bit(e);
            }
            k^=1;
        }while(v<2*r);
        return k;
    };
    Z a={},b={};
    int odd=trace(2*r+idx(ends),a);
    if(!odd){int odd2=trace(2*r+idx(ends&(ends-1)),b);assert(!odd2);}
    for(int j=0;j<2;j++)for(U y=j?q.edges:p.edges;y;y&=y-1){
        auto [s,t0]=graph[idx(y)];tok[j][s]=tok[j][t0]=0;
    }
    return odd?Choice{orig,other}:Choice{a,b};
}
bool conflict(Choice c,Lin&eq,bool& change){
    Z a=eq.red(c.a),b=eq.red(c.b);
    if(!(a.a|a.b)||!(b.a|b.b))return true;
    if(a.mask()&&b.mask()){
        if(!((a.a==b.a && a.b==b.b)||(a.a==b.b && a.b==b.a)))return true;
    }
    change=true;
    return eq.add(!a.mask()?b:a);
}
bool derive(Lin& eq){
    choices.clear();
    bool keep=false;
    for(int i=0;i<(int)paths.size();i++)for(int j=0;j<i;j++){
        auto p=paths[i],q=paths[j];
        if((p.support&q.support)>>r)continue;
        ++visits;
        Choice c=pairtest(p,q);
        if(!conflict(c,eq,keep))return false;
        choices.push_back(c);
    }
    while(keep){
        keep=false;
        for(auto c:choices)if(!conflict(c,eq,keep))return false;
    }
    return true;
}
bool splitdfs(Lin &eq){
    bool keep=true;
    while(keep){
        keep=false;
        for(auto c:choices)if(!conflict(c,eq,keep))return false;
    }
    vector<int> maybe;
    for(int i=0;i<(int)paths.size();i++)if(status(paths[i].edges,eq))maybe.push_back(i);
    if(maybe.empty()||covered(maybe,minhit-1,paths[maybe[0]].support))return false;
    if(!maybe.empty()){
        int key=-1;
        for(int i:maybe)if(status(paths[i].edges,eq)<0){key=i;break;}
        if(key<0)return dfs(eq);
        for(int label:{1,2,0}){
            Lin ext=eq;
            if(ext.add(label==2?Z{paths[key].edges|bit(W),0}:Z{paths[key].edges,U(label)<<W})&&splitdfs(ext))return true;
        }
        return false;
    }
    return false;
}
