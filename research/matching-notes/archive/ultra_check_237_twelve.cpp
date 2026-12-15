// Necessary conditions on six base pairs. GF(3) linear equations.
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
#include <ctime>
using namespace std;
using U=unsigned long long;
U bit(int i){return 1ULL<<i;}
int idx(U i){return __builtin_ctzll(i);}
int wt(U i){return __builtin_popcountll(i);}
U edge[12][12];
struct W{
    U a,b;
    W operator-()const{return {b,a};}
    W operator-(W v)const{
        U x=a|b,y=v.a|v.b;
        return {(a&~y)|(v.b&~x)|(b&v.a),(b&~y)|(v.a&~x)|(a&v.b)};
    }
};
struct Eq{
    W p[60];
    W reduce(W x)const{
        while(x.a|x.b){
            int i=idx(x.a|x.b);
            if(i==60 || !p[i].a)return x;
            x=x-((x.b&bit(i))?-p[i]:p[i]);
        }
        return x;
    }
    bool add(W x){
        x=reduce(x);
        if(!(x.a|x.b))return true;
        int i=idx(x.a|x.b);
        if(i==60)return false;
        if(x.b&bit(i))x=-x;
        p[i]=x;
        return true;
    }
};
vector<U> pm[4096];
struct Flip{U pos,neg;int other;};
vector<Flip> quad;
bool haspm(int mask,U graph){
    for(U x:pm[mask])if(!(x&~graph))return true;
    return false;
}
long long nodes[16],ok[16],budget;
int sets[15];
struct Cycle{int support;U edges;int reverse;};
vector<Cycle> all,choose[64];
int mark[64];
bool timeout=false;
int startLength;
U example[15];
bool bip=false;
void go(int step,int seen,U graph,const Eq&old){
    if(!budget--){timeout=true;return;}
    nodes[step]++;
    if(step==15){
        if(nodes[step]<=1){
            cout<<"possible "<<graph<<"   ";
            for(U v:example)cout<<v<<" ";
            cout<<endl;
        }
        return;
    }
    int S=sets[step];
    for(int b=S;b;b&=b-1)if(mark[S^(b&-b)]){
        example[step]=0;
        go(step+1,seen,graph,old);return;
    }
    for(auto c:choose[S]){
        if((step==0||startLength==4) && wt(c.support)!=startLength)continue;
        if(step==0 && seen==0 && c.edges!=choose[S][startLength==3?0:32].edges)continue;
        if(wt(c.support)==3 && mark[63^c.support])continue;
        if(bip){if(c.reverse && c.reverse!=c.support)continue;}else if(c.reverse&~seen)continue;
        U G=graph|c.edges;
        Eq eq=old;
        if(!eq.add({c.edges,bit(60)}))continue;
        bool good=true;
        if(G!=graph)for(const auto &q:quad)if(((q.pos|q.neg)&~G)==0 && haspm(q.other,G)){
            if(!eq.add({q.pos,q.neg})){good=false;break;}
        }
        if(!good)continue;
        // Reject if some already present PM is forced to have label 2.
        for(U x:pm[4095])if(!(x&~G)){
            W z=eq.reduce({x,0});
            if(z.b==bit(60)&&!z.a){good=false;break;}
        }
        if(!good)continue;
        example[step]=c.edges;
        ok[step]++;
        mark[c.support]++;
        go(step+1,seen|c.support,G,eq);
        --mark[c.support];
        if(timeout)return;
    }
}
int main(int argc,char**argv){
    if(argc<2)return 1;
    bip=argc>2;
    int e=0;
    for(int i=0;i<12;i++)for(int j=0;j<i;j++)if(i/2!=j/2)edge[i][j]=edge[j][i]=bit(e++);
    pm[0].push_back(0);
    for(int a=1;a<4096;a++){
        int i=idx(a);
        for(int j=i+1;j<12;j++)if((a>>j)&1)
            for(auto x:pm[a^(1<<i)^(1<<j)])pm[a].push_back(x|edge[i][j]);
        if(wt(a)==4)
            for(U x:pm[a])for(U y:pm[a])if(x<y)quad.push_back({x,y,4095^a});
    }
    for(int size:{3,4})for(int mask=0;mask<64;mask++)if(wt(mask)==size){
        vector<int> p;
        for(int i=0;i<6;i++)if((mask>>i)&1)p.push_back(i);
        do{
            if(p[1]>p.back())continue;
            for(int d=0;d<64;d++)if(!(d&~mask)){
                U E=0;
                for(int j=0;j<size;j++){
                    int a=p[j],b=p[(j+1)%size];
                    E|=edge[2*a+((d>>a)&1)][2*b+1-((d>>b)&1)];
                }
                for(int S=0;S<64;S++)if(wt(S)==4&&!(mask&~S))choose[S].push_back({mask,E,d});
            }
        }while(next_permutation(p.begin()+1,p.end()));
    }
    int count=0;
    for(int i=0;i<64;i++)if(wt(i)==4){sets[count++]=i;assert(choose[i].size()==80);}
    Eq eq={};
    for(startLength=3;startLength<=4;startLength++){
        budget=atoll(argv[1]);timeout=false;
        fill(nodes,nodes+16,0);fill(ok,ok+16,0);
        go(0,0,0,eq);
        cout<<"start "<<startLength<<" exhausted="<<!timeout<<endl;
        for(int i=0;i<=15;i++)cout<<i<<' '<<nodes[i]<<' '<<ok[i]<<endl;
    }
}
