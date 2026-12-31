// Empty-bigon reduction closure, signed arrival words. No scripts from third parties.
#include <algorithm>
#include <iostream>
#include <cassert>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
#include <cstdlib>
#include <queue>
using namespace std;
static constexpr int M=125,INF=999;
using word=basic_string<char>;
static inline int ent(char x){return (signed char)x;}
static int lab(char x){return abs(ent(x));}
static bool lens(const word& b,int i){
    return abs(ent(b[i])+ent(b[i+1]))==1 && ent(b[i])*ent(b[i+1])<0;
}
word cut(const word& b,int i){
    int lo=min(lab(b[i]),lab(b[i+1]));
    word c;
    for(int j=0;j<(int)b.size();j++){
        if(j==i || j==i+1)continue;
        int v=ent(b[j]);
        if(abs(v)>lo)v+=(v>0?-2:2);
        c.push_back(char(v));
    }
    return c;
}
struct Problem{
    int n,Y,pos[M+2]={},B[M+2]={},dist[2][M+2];
    bool taken[M+2]={};
    int next(int v,int s,int dir)const{
        if(!s)return (v+dir<1 || v+dir>n)?0:v+dir;
        return B[pos[v]+dir];
    }
    bool path(int v,int s,int k){
        if(dist[s][v]>k || taken[v])return false;
        if(s==1 && v==Y)return true;
        if(v==Y)return false;
        taken[v]=true;
        bool ans=path(next(v,s,-1),1-s,k-1)||path(next(v,s,1),1-s,k-1);
        taken[v]=false;
        return ans;
    }
    int calc(const word& b,int cap){
        n=b.size();Y=lab(b.back());
        if(n==Y)return 1;
        for(int i=1;i<=n;i++){pos[lab(b[i-1])]=i;B[i]=lab(b[i-1]);}
        for(auto &a:dist)fill(a,a+M+2,INF);
        int q[2*M+2],l=0,r=0;
        q[r++]=2*Y+1;dist[1][Y]=1;
        while(l<r){
            int z=q[l++],v=z/2,s=z%2;
            for(int dir:{-1,1}){
                int x=next(v,1-s,dir);
                if(!x || dist[1-s][x]!=INF)continue;
                dist[1-s][x]=dist[s][v]+1;
                q[r++]=2*x+(1-s);
            }
        }
        for(int k=dist[1][n];k<=cap;k+=2)if(path(n,1,k))return k;
        return INF;
    }
};
static long long states,tests,fail,spirals,unsafe;
void show(const word& t){
    for(auto x:t)cout<<" "<<ent(x);
}
void root(int m,int s){
    word src;
    for(int i=1;i<=m;i++)src.push_back(char(((i*s+m)%(2*m+1))-m));
    unordered_set<word> seen{src};
    while(!seen.empty()){
        unordered_set<word> next;
        for(const auto& b:seen){
            states++;
            int n=b.size();
            if(n<3)continue;
            int g=Problem{}.calc(b,n-2);
            int count=0,good=0;
            for(int i=0;i<n-1;i++)if(lens(b,i)){
                word c=cut(b,i);++count;
                if(g!=INF){
                    int h=Problem{}.calc(c,g);
                    if(h<=g)++good;
                    else{
                        if(!unsafe) {cout<<"unsafe start "<<m<<" "<<s<<" g "<<g<<" i "<<i<<" b";show(b);cout<<endl;}
                        unsafe++;
                    }
                }
                next.insert(c);
            }
            if(!count){
                for(int j=0;j<n;++j)assert(lab(b[j])==j+1);
                spirals++;continue;
            }
            if(g!=INF){
                tests++;
                if(!good && ++fail<8){
                    cout<<"FAIL root "<<m<<" "<<s<<" g "<<g<<" b";show(b);cout<<endl;
                }
            }
        }
        seen.swap(next);
    }
}
int main(int argc,char**argv){
    int maxn=argc>1?atoi(argv[1]):40;
    assert(maxn<=M);
    for(int m=3;m<=maxn;++m){
        for(int s=2;s<=m;s++)if(gcd(2*m+1,s)==1)root(m,s);
        if(m%5==0||m==maxn)cout<<"m states tests fails spirals unsafe "<<m<<" "<<states<<" "<<tests<<" "<<fail<<" "<<spirals<<" "<<unsafe<<endl;
    }
}

