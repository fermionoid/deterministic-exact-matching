// Build witnesses only when necessary. Simple graphs. 0 means arbitrarily many terminals.
#include "ultra_check_240_rank.hpp"
#include "ultra_check_240_prune.hpp"
vector<int> labels;
long long budget,used,ct[64],pass[64];
bool aborted=false,got=false;
int startlen,limitX,at[64][64];
struct Arm{int a,b,len;array<int,12> route; U support;};
vector<Path> marks;
int maxX,maxE;
void propose(int i,int j,int len,int mx,Arm arm,vector<Arm>&out){
    if(!len){
        arm.support|=bit(i+r)|bit(j+r);
        for(auto p:marks)if(!(p.support&arm.support))return;
        arm.a=i;arm.b=j;
        out.push_back(arm);return;
    }
    for(int v=0;v<2*r;v++)if(!(arm.support&bit(v/2))){
        if(v/2>mx||(v/2==mx&&v%2))continue;
        Arm a=arm;
        a.route[a.len++]=v;
        a.support|=bit(v/2);
        propose(i,j,len-1,mx+(v/2==mx),a,out);
    }
}
void consider(int f,int g,int X,int R,vector<Arm>&out,size_t threshold){
    int h=r-(f<r)-(g<r);
    for(int l=startlen;l<=h;l++){
        for(int i=0;i<=X && (!limitX||i<limitX);i++)if(i+r!=f&&i+r!=g)
        for(int j=i+1;j<=X+(i==X)&&(!limitX||j<limitX);j++)if(j+r!=f&&j+r!=g){
            Arm a={};
            // Generate paths on all pairs, then discard forbidden positions.
            size_t old=out.size();
            propose(i,j,l,R,a,out);
            size_t next=old;
            for(size_t k=old;k<out.size();k++)if(!(out[k].support&(bit(f)|bit(g))))out[next++]=out[k];
            out.resize(next);
            if(out.size()>=threshold){aborted=true;return;}
        }
    }
}
bool inspect(int X,int R,Lin&eq,vector<U>&positives){
    t=X;maxX=max(maxX,X);maxE=max<int>(maxE,graph.size());
    for(int i=0;i<2*r+t;i++)adj[i].clear();
    for(int i=0;i<(int)graph.size();i++){
        auto [u,v]=graph[i];adj[u].emplace_back(v,i);adj[v].emplace_back(u,i);
    }
    paths.clear();cycles.clear();
    for(int i=0;i<R;i++)go(2*i,2*i+1,bit(i),0);
    for(int j=0;j<t;j++){
        int x=2*r+j;
        go(x,x,bit(r+j),0);
    }
    if(paths.size()+cycles.size()>cap){aborted=true;return false;}
    for(U z:cycles)if(!eq.add({z,0}))return false;
    for(int j=0;j<(int)marks.size();j++)
        if(!eq.add(labels[j]==1?Z{marks[j].edges,bit(W)}:Z{marks[j].edges|bit(W),0}))return false;
    for(auto p:paths)if(wt(p.support)<startlen+2&&!eq.add({p.edges,0}))return false;
    if(!derive(eq))return false;
    bool change;
    do{
        change=false;
        positives.clear();
        for(auto p:paths){
            int c=status(p.edges,eq);
            if(c>0)positives.push_back(p.support);
        }
        for(auto p:paths){
            bool zero=wt(p.support)<startlen+2;
            for(U w:positives)if(!(p.support&w)){zero=true;break;}
            if(!zero||status(p.edges,eq)==0)continue;
            if(!eq.add({p.edges,0}))return false;
            change=true;
        }
    }while(change);
    return true;
}
void visit(int X,int R);
bool force(int X,int R,Arm a,bool deep=true){
    int n0=graph.size();
    auto add=[](int x,int y)->U{
        if(at[x][y]<0){
            at[x][y]=at[y][x]=graph.size();
            graph.emplace_back(x,y);
        }
        return bit(at[x][y]);
    };
    int last=2*r+a.a;
    U mask=0;
    for(int i=0;i<a.len;i++){
        mask|=add(last,a.route[i]);last=a.route[i]^1;
        R=max(R,1+a.route[i]/2);
    }
    mask|=add(last,2*r+a.b);
    marks.push_back({mask,a.support});
    bool ok=false;
    for(int value=1;value<=(marks.size()==1?1:2);value++){
    labels.push_back(value);
    if(deep)visit(max(X,a.b+1),R);
    else{
        vector<U> P;Lin eq={};
        if(graph.size()<=W&&2*r+max(X,a.b+1)<63)ok=inspect(max(X,a.b+1),R,eq,P);
        else aborted=true;
    }
    labels.pop_back();
    if(ok||aborted||got)break;
    }
    marks.pop_back();
    while((int)graph.size()>n0){
        auto [x,y]=graph.back();at[x][y]=at[y][x]=-1;graph.pop_back();
    }
    return ok;
}
void visit(int X,int R){
    if(++used>budget || graph.size()>W || 2*r+X>=63 ||marks.size()>=60){aborted=true;return;}
    int level=marks.size();
    ct[level]++;
    Lin eq={};vector<U> positives;
    if(!inspect(X,R,eq,positives))return;
    pass[level]++;
    bool found=false;
    vector<Arm> best;
    // Pair of resources must include a vertex of first marked path and a
    // second resource in some known positive path avoiding that vertex.
    if(r==3&&level<3){
        // Avoid the other two F resources. The next singleton F has not been named yet.
        vector<Arm> next;
        int i=(level+1)%3,j=(level+2)%3;
        consider(i,j,X,R,next,10000000);
        for(auto a:next){
            force(X,R,a);
            if(aborted||got)return;
        }
        return;
    }
    vector<pair<int,int>> uncovered;
    U first=marks[0].support;
    for(U b=first;b;b&=b-1){
        int i=idx(b);
        U next=(bit(r+X)-1)^bit(i);
        for(U a:positives)if(!(a&bit(i)))next&=a;
        for(U y=next;y;y&=y-1){
            int j=idx(y);
            if(j<r && j>=R)continue;
            if((first&bit(j))&&j<i)continue;
            uncovered.emplace_back(min(i,j),max(i,j));
        }
    }
    sort(uncovered.begin(),uncovered.end());
    for(auto [i,j]:uncovered){
        vector<Arm> options,accepted;
        consider(i,j,X,R,options,1000000);
        for(auto a:options){
            bool can=true;
            for(U b:positives)if(!(b&a.support)){can=false;break;}
            if(!can)continue;
            if(force(X,R,a,false))accepted.push_back(a);
            if(found&&accepted.size()>=best.size())break;
        }
        if(accepted.empty())return;
        if(!found||accepted.size()<best.size()){found=true;best.swap(accepted);}
    }
    if(!found){
        if(splitdfs(eq)){
            got=true;
            cout<<"FOUND X="<<X<<" R="<<R<<" edges ";
            for(int i=0;i<(int)graph.size();i++)cout<<graph[i].first<<","<<graph[i].second<<","<<ans[i]<<" ";
            cout<<endl;
        }
        return;
    }
    for(auto a:best){
        force(X,R,a);
        if(aborted||got)return;
    }
}
int main(int argc,char**argv){
    if(argc!=5)return 1;
    r=atoi(argv[1]);limitX=atoi(argv[2]);startlen=atoi(argv[3]);budget=atoll(argv[4]);
    assert(3<=r&&r<=7&&1<=startlen&&startlen<=r-2);
    for(auto &row:at)fill(row,row+64,-1);
    cap=100000;
    Arm a={};
    a.a=0;a.b=1;a.len=startlen;
    for(int i=0;i<startlen;i++)a.route[i]=2*i;
    a.support=(bit(startlen)-1)|bit(r)|bit(r+1);
    force(0,0,a);
    cout<<"r="<<r<<" X="<<limitX<<" shortest="<<startlen<<" tests="<<used<<" stopped="<<aborted<<" found="<<got<<" maxX="<<maxX<<" maxE="<<maxE<<" dfs="<<calls<<" plucker="<<tried<<" fail="<<nonrank<<" examined="<<visits<<" pairs="<<pairs<<" depths";
    for(int i=1;i<64&&ct[i];i++)cout<<" "<<ct[i]<<"/"<<pass[i];
    cout<<endl;
}
