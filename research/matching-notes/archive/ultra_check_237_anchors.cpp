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

struct Need {U pair;int join;int rhs;vector<U> options;};
vector<Need> needs;
U bench[2];int minlen;
long long count1[50],budget;
bool incomplete;
long long rejected;
int aa[6],bb[6];
vector<U> survivors;
bool valid(U G,Eq&eq){
    for(const auto &q:quad)if(((q.pos|q.neg)&~G)==0 && haspm(q.other,G))
        if(!eq.add({q.pos,q.neg}))return false;
    for(U x:pm[4095])if(!(x&~G)){
        W z=eq.reduce({x,0});
        if(z.b==bit(60)&&!z.a)return false;
    }
    return true;
}
void visit(int step, U G, const Eq &old){
    if(!budget--){incomplete=true;return;}
    count1[step]++;
    if(step==needs.size()){
        if(count1[step]<=2)cout<<"possible "<<G<<endl;
        survivors.push_back(G);return;
    }
    const Need&q=needs[step];
    for(auto v:q.options)if(!(v&~G)){
        W z=old.reduce({v,q.rhs?bit(60):0});
        if(!(z.a|z.b)){visit(step+1,G,old);return;}
    }
    for(U v:q.options){
        Eq eq=old;
        if(!eq.add({v,q.rhs?bit(60):0}))continue;
        if(!valid(G|v,eq))continue;
        visit(step+1,G|v,eq);
        if(incomplete)return;
    }
}
void start(int len,long long maxVisit){
    minlen=len;
    needs.clear();survivors.clear();
    U base=0;
    for(int i=0;i<6;i++){
        aa[i]=3<<(2*i);
        bb[i]=i>=len?aa[i]:((1<<(2*i))|(1<<(2*((i+1)%len)+1)));
        base|=pm[bb[i]][0];
    }
    for(int j=5;j>=1;j--)for(int i=0;i<j;i++)for(int h=0;h<2;h++){
        if(i>=len)continue;
        int *T=h?bb:aa;
        int used=T[i]|T[j];
        U pair=pm[T[i]][0]|pm[T[j]][0];
        Need nd={pair,used,1-h,{}};
        for(U v:pm[4095^used]){
            U M=v|pair;
            if(!h&&wt(M)<len)continue;
            if(h){
                int diff=0;
                for(int k=0;k<6;k++){
                    U b=pm[bb[k]][0];
                    if(b)diff+=!(M&b);
                    else {
                        bool touching=false;
                        for(int x:{2*k,2*k+1})for(int y=0;y<12;y++)if(edge[x][y]&M)touching=true;
                        diff+=touching;
                    }
                }
                if(diff<len)continue;
            }
            nd.options.push_back(M);
        }
        needs.push_back(nd);
    }
    Eq eq={};
    eq.add({base,bit(60)});
    budget=maxVisit;
    incomplete=false;
    fill(count1,count1+50,0);
    visit(0,base,eq);
    cout<<"s="<<len<<" complete="<<!incomplete<<" levels="<<needs.size()<<endl;
    for(int j=0;j<=needs.size();j++)cout<<count1[j]<<" ";
    cout<<endl;
}
int main(int argc,char**argv){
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

    if(argc<3)return 1;
    start(atoi(argv[1]),atoll(argv[2]));
}
