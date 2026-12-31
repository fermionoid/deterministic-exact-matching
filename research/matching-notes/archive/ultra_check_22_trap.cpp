// Generate candidate graphs only. All results to be verified by an independent matching DP.
#include <cstdio>
#include <algorithm>
#include <vector>
#include <random>
#include <array>
#include <cmath>
#include <cstdlib>
using namespace std;
using U=unsigned long long;
const int B=30;
int n,N,mode;
U one(int k){return 1ull<<k;}
int hi(U x){return 63-__builtin_clzll(x);}
struct Edge {int u,v,w;};
using G=vector<Edge>;
struct Arc {int y,e,w;};
mt19937_64 rng(622);
int ran(int x){return rng()%x;}
struct Val {
 int a,b,c;double s;U tag;
};
struct Eval {
 Arc adj[2*B][2*B];int deg[2*B]={};
 U rows[64]={};U target,tag=0,cover=0;
 int cap,m,lim=0,minW;
 int z[B][B];U orig[B][B];int Q[B],D[B];
 bool add(U x){
    while(x>1){int k=hi(x); if(!rows[k]){rows[k]=x;return true;}x^=rows[k];}
    return !x;
 }
 bool cycles(int i,int x,int mask,int w,U path) {
    if(++lim>35000)return false;
    for(int j=0;j<deg[x];++j){
        auto [y,e,a]=adj[x][j];
        int t=y/2;
        if(t<i)continue;
        if(t==i){
            U v=path|one(e);
            if(y!=2*i||v==target)continue;
            if(w+a<0)return false;
            if(w+a<cap||(w+a==cap&&v<target)){
                cover|=v;
                if(!add(v))return false;
            }
        }else if(!(mask>>t&1) && (minW<0 || w+a<=cap)){
            if(!cycles(i,y^1,mask|1<<t,w+a,path|one(e)))return false;
        }
    }
    return true;
 }
 void paths(int i,int x,int mask,int w,U path){
    if(++lim>400000)return;
    for(int j=0;j<deg[x];++j){
        auto [y,e,a]=adj[x][j]; int t=y/2;
        if(mask>>t&1)continue;
        U v=path|one(e);
        if(t<n && !(y&1) && (w+a<z[i][t] || (w+a==z[i][t] && v<orig[i][t]))){
            int b=1<<((t-i+n)%n);
            D[i]&=~b;
            if(w+a+cap<z[i][t] || !__builtin_parityll((v^orig[i][t])&tag))Q[i]&=~b;
        }
        if(minW<0||w+a<=cap)paths(i,y^1,mask|1<<t,w+a,v);
    }
 }
 Val eval(const G& g){
    Val fail{n,n,n,1e7,0};
    m=g.size();cap=0;minW=0;
    for(int i=0;i<m;++i){
        auto [u,v,w]=g[i];
        if(i<n){cap+=w;if(i>0)rows[i]=one(i);}
        minW=min(minW,w);
        adj[u][deg[u]++]={v,i,w};adj[v][deg[v]++]={u,i,w};
    }
    if(cap<=0)return fail;
    target=one(n)-1;
    for(int i=0;i<N;++i)if(!cycles(i,2*i+1,1<<i,0,0))return fail;
    
    if((cover&target)!=target)return fail;tag=1;
    for(int i=1;i<m;++i)if(rows[i]?__builtin_parityll(rows[i]&tag):ran(2))tag|=one(i);
    for(int i=0;i<n;++i){
        Q[i]=D[i]=target;
        U u=0;int w=0;
        for(int j=i;j<n+i;++j){
            z[i][j%n]=w;orig[i][j%n]=u;
            u|=one(j%n);w+=g[j%n].w;
        }
        paths(i,2*i+1,1<<i,0,0);
    }
    if(lim>400000)return fail;
    int T[3][B]={};
    int gap=0,roots[3]={},splits[3]={},cnt=0,bad=0,pop=0,combined=0;
    for(int d=0;d<n;++d)for(int i=0;i<n;++i){
        int w=1<<d;
        if(!(Q[i]&w))continue;
        pop++;
        for(int t=0;t<3;t++){
            bool ok=d==0 || (t&&(D[i]&w));
            int start=0;
            for(int h=1;h<=d;++h){
                if(T[t][i]>>(h-1)&1)start=h;
                if((T[t][(i+h)%n]>>(d-h)&1) && (t<2?start==h:(T[t][i]&((1<<d)-(1<<(h-1)))))){
                    ok=true;
                    if(d==n-1)splits[t]++;
                    else break;
                }
            }
            if(ok){
                T[t][i]|=w;
                if(d==n-1)roots[t]++;
                if(t==2)cnt+=d+1;
            }else if(t==2)bad++;else if(t==0)gap+=(D[i]&w)?3:1;
        }
    }
    for(int i=0;i<n;++i){
        int a=hi(T[2][i]&((1<<(n-1))-1))+1,b=1;
        for(int l=n-1;l>1;--l)if(T[2][(i+n-l)%n]>>(l-1)&1){b=l;break;}
        combined+=max(0,a+b-n+1);
    }
    int traps=0,gapD=0,gapC=0;
    for(int i=0;i<n;++i){
        gapD+=__builtin_popcount(D[i]&~T[0][i]);
        gapC+=__builtin_popcount(T[2][i]&~T[1][i]);
        for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k){
            if(!(D[i]>>(j-i-1)&1) || !(D[j]>>(k-j-1)&1) || !(D[k]>>(n+i-k-1)&1))continue;
            if(!(Q[i]>>(k-i-1)&1) && !(Q[j]>>(n+i-j-1)&1) && !(Q[k]>>(n+j-k-1)&1))traps++;
        }
    }
    double s=roots[0]*5+splits[0]*1.4+pop*0.08-gap*.3-traps*12-60*gapD-40*gapC;
    if(traps>0&&ran(50)==0){
        printf("TRAP %d\n[",traps);
        for(int i=0;i<N;++i)printf("(%d,%d,0,0),",2*i,2*i+1);
        for(int i=0;i<(int)g.size();++i)printf("(%d,%d,%d,%d),",g[i].u,g[i].v,g[i].w,int(tag>>i&1));
        puts("]");fflush(stdout);
    }
    
    if(gapC||gapD){printf("GAP D=%d C=%d\n",gapD,gapC);}
    
    return {roots[0],roots[1],roots[2],s,tag};
 }
};
Val run(const G& g){Eval e;return e.eval(g);}
void print(const G& g,Val val){
    printf("n=%d N=%d roots=%d,%d,%d score=%.3f\n[",n,N,val.a,val.b,val.c,val.s);
    for(int i=0;i<N;++i)printf("(%d,%d,0,0),",2*i,2*i+1);
    for(int i=0;i<(int)g.size();++i)printf("(%d,%d,%d,%d),",g[i].u,g[i].v,g[i].w,int(val.tag>>i&1));
    puts("]");fflush(stdout);
}
bool valid(const G&g,int u,int v){
    if(u/2==v/2)return false;
    for(auto e:g)if((e.u==u&&e.v==v)||(e.u==v&&e.v==u))return false;
    return true;
}
Edge gen(const G& g,int x=-1){
    for(int a=0;a<100;++a){
        int u=x<0?ran(2*N):x,v=ran(2*N);
        if((!mode||ran(4)) && ((u^v)&1))v^=1;
        if(valid(g,u,v))return {u,v, mode&&ran(4)==0?ran(180)+1:1};
    }
    return {-1,-1,0};
}
int main(int argc,char**argv){
    n=atoi(argv[1]);N=n+atoi(argv[2]);mode=atoi(argv[3]);rng.seed(atoi(argv[4]));
    int ma=n,mc=n;double global=1e7;
    for(int runno=0;runno<atoi(argv[5]);++runno){
        G g;
        Val val;
        do{
            g.clear();
            for(int i=0;i<n;++i)g.push_back({2*i+1,(2*i+2)%(2*n),100});
            int k=n-2+ran(n);
            for(int i=0;i<k;++i){auto e=gen(g);if(e.u>=0)g.push_back(e);}
            val=run(g);
        }while(!val.tag);
        for(int j=0;j<4000;++j){
            if(val.a<ma||val.c<mc||val.s<global-1){
                ma=min(ma,val.a);mc=min(mc,val.c);global=min(global,val.s);
                print(g,val);if(!ma)return 0;
            }
            G p=g;
            int count=ran(6)==0?2:1;
            while(count--){
                int h=ran(mode?11:7);
                int t=p.size()>n?n+ran(p.size()-n):0;
                if(h<=1||!t){
                    auto e=gen(p);if(e.u>=0&&p.size()<62)p.push_back(e);
                }else if(h==2){p.erase(p.begin()+t);}
                else if(h<=6){
                    auto e=gen(p,h==3?-1:(ran(2)?p[t].u:p[t].v));if(e.u>=0)p[t]=e;
                }else{
                    if(ran(3)==0)t=ran(n);
                    int w=ran(3)==0?ran(501)-250:p[t].w+ran(301)-150;
                    p[t].w=mode>=2?w:max(0,w);
                }
            }
            Val r=run(p);
            double temp=0.25+3.2*(1.-(j%1000)/1000.);
            if(r.s<=val.s||rng()%1000000<exp((val.s-r.s)/temp)*1e6){g=p;val=r;}
        }
    }
}
