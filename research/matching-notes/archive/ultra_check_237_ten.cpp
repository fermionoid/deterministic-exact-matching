// 5 designated PM edges. Test local necessary equations on all 10 triples.
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
using namespace std;
using U=unsigned long long;
U bit(int i){return 1ULL<<i;}
int idx(U i){return __builtin_ctzll(i);}
U edge[10][10],base;
struct W{
    U a,b;
    W operator-()const{return {b,a};}
    W operator-(W v)const{
        U x=a|b,y=v.a|v.b;
        return {(a&~y)|(v.b&~x)|(b&v.a),(b&~y)|(v.a&~x)|(a&v.b)};
    }
};
struct Eq{
    W p[46];
    bool add(W x){
        while(x.a|x.b){
            int i=idx(x.a|x.b);
            if(i==45)return false;
            if(x.b&bit(i))x=-x;
            if(p[i].a)x=x-p[i];
            else{p[i]=x;break;}
        }
        return true;
    }
};
vector<U> pm[1<<10];
struct Flip{U pos,neg;int other;};
vector<Flip> quad;
bool haspm(int mask,U graph){
    for(U x:pm[mask])if((x&~graph)==0)return true;
    return false;
}
long long nodes[11],ok[11];
struct Triple{int a,b,c;};
vector<Triple> order;
U chosen[10];
void go(int step,int seen,U graph,Eq&old){
    nodes[step]++;
    if(step==10){
        if(nodes[step]<=2){
            cout<<"possible: "<<graph<<" ";
            for(U t:chosen)cout<<t<<" ";
            cout<<endl;
        }
        return;
    }
    auto [a,b,c]=order[step];
    for(int u=0;u<2;u++)for(int v=0;v<2;v++)for(int w=0;w<2;w++){
        if(((u<<a)|(v<<b)|(w<<c))&~seen)continue;
        U pos=edge[2*a+u][2*b+1-v]|edge[2*b+v][2*c+1-w]|edge[2*c+w][2*a+1-u];
        Eq eq=old;
        // all PM edge weights normalized to zero
        if(!eq.add({pos,bit(45)}))continue;
        U G=graph|pos;
        bool valid=true;
        for(auto &q:quad)if(((q.pos|q.neg)&~G)==0 && haspm(q.other,G)){
            if(!eq.add({q.pos&~base,q.neg&~base})){valid=false;break;}
        }
        if(!valid)continue;
        chosen[step]=pos;
        ok[step]++;
        go(step+1,seen|(1<<a)|(1<<b)|(1<<c),G,eq);
    }
}
int main(){
    int e=0;
    for(int i=0;i<10;i++)for(int j=0;j<i;j++){
        edge[i][j]=edge[j][i]=bit(e++);
        if(i/2==j/2)base|=edge[i][j];
    }
    pm[0].push_back(0);
    for(int a=1;a<1024;a++){
        int i=idx(a);
        for(int j=i+1;j<10;j++)if((a>>j)&1)
            for(auto x:pm[a^(1<<i)^(1<<j)])pm[a].push_back(x|edge[i][j]);
        if(__builtin_popcount(a)==4)
            for(U x:pm[a])for(U y:pm[a])if(x<y)quad.push_back({x,y,1023^a});
    }
    for(int i=2;i<5;i++)for(int j=1;j<i;j++)for(int k=0;k<j;k++)order.push_back({k,j,i});
    Eq eq={};
    go(0,0,base,eq);
    for(int i=0;i<=10;i++)cout<<i<<' '<<nodes[i]<<' '<<ok[i]<<endl;
}
