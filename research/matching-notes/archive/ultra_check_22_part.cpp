// Candidate search via homogeneous linear constraints. Follow up by checking exact integer costs in Python.
// X edges 0..N-1 are cost/tag zero. F edges are numbered 0..m-1 internally, i.e. Python edge N+i.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <algorithm>
#include <random>
#include <vector>
#include <utility>
#include <cstring>
using namespace std;
using U=unsigned long long;
U bit(int i){return 1ull<<i;}
int low(U x){return __builtin_ctzll(x);}
mt19937_64 rng;
int ran(int m){return rng()%m;}
constexpr int M=52,B=13,C=300;
struct LP{
 double tab[2*M+1][C+2];
 int bas[2*M],non[C+2],m,n;
 void reset(int d,int rows){
    m=2*d;n=rows;
    for(int i=0;i<m;++i){
        fill(tab[i],tab[i]+n,0.);
        tab[i][n]=1;bas[i]=n+i;
    }
    for(int j=0;j<n;++j){non[j]=j;tab[m][j]=-1;}
    tab[m][n]=0;
 }
 void add(int j,U left,U right){ // (left-right) dot costs > 0
    for(U z=left^right;z;z&=z-1){
        int k=low(z);
        double v=(left>>k&1)?1:-1;
        tab[2*k][j]=v;tab[2*k+1][j]=-v;
    }
 }
 bool solve(double *res){
    for(int t=0;t<600;++t){
        int j=-1;
        for(int k=0;k<n;++k)if(tab[m][k]<-1e-7 && (j<0 || (t<80?tab[m][k]<tab[m][j]:non[k]<non[j])))j=k;
        if(j<0){
            fill(res,res+m/2,0.);
            for(int k=0;k<n;++k)if(non[k]>=n){int h=non[k]-n;res[h/2]+=(h%2?-1:1)*tab[m][k];}
            return true;
        }
        int i=-1;double best=1e40;
        for(int k=0;k<m;++k)if(tab[k][j]>1e-8){
            double a=tab[k][n]/tab[k][j];
            if(i<0||a<best-1e-8||(fabs(a-best)<1e-8&&bas[k]<bas[i])){i=k;best=a;}
        }
        if(i<0)return false;
        double inv=1./tab[i][j];
        tab[i][j]=1.;
        for(int k=0;k<=n;++k)tab[i][k]*=inv;
        for(int a=0;a<=m;++a)if(a!=i&&fabs(tab[a][j])>1e-9){
            double q=tab[a][j];tab[a][j]=0.;
            for(int k=0;k<=n;++k)tab[a][k]-=q*tab[i][k];
        }
        swap(non[j],bas[i]);
    }
    return false;
 }
};
LP lp;
int N,n,mode;
int parity(U a){return __builtin_parityll(a);}
long attempts=0,lpcalls=0,feas=0;
struct Test{
 int e[2*B][2*B]={};
 int u[M],v[M],m=0;
 U adj[2*B]={};
 U base[M]={};
 U pm[C];int cnt=0;
 U goal=0;
 vector<pair<U,U>> req;
 U id(int a,int b){
    if((a^1)==b)return 0;
    if(e[a][b]==0){
        if(m>=M-1)return 0;
        u[m]=a;v[m]=b;
        e[a][b]=e[b][a]=++m;
        adj[a]|=bit(b);adj[b]|=bit(a);
    }
    return bit(e[a][b]-1);
 }
 bool eq(U z){
    while(z>1){
        int i=63-__builtin_clzll(z);
        if(!base[i]){base[i]=z;return true;}z^=base[i];
    }
    return !z;
 }
 void init(){
    for(int i=0;i<2*N;++i)adj[i]=bit(i^1);
    for(int i=0;i<n;++i)goal|=id(2*i+1,(2*i+2)%(2*n));
    for(int i=1;i<n;++i)base[i]=bit(i);
 }
 void enumerate(U un,U F){
    if(cnt>=C-20)return;
    if(!un){if(F&&F!=goal)pm[cnt++]=F;return;}
    int x=low(un);
    for(U z=adj[x]&un;z;z&=z-1){
        int y=low(z);
        enumerate(un^bit(x)^bit(y),F|id(x,y));
    }
 }
 bool path(int a,int b,bool small=false){
    U gs=0,alt=0;
    for(int i=a;i!=b;i=(i+1)%n)gs|=bit(i);
    vector<int> idx;
    for(int i=0;i<N;++i){
        if(i==a||i==b)continue;
        if(small && i<n && i!=(a+n-1)%n && i!=(b+1)%n)continue;
        idx.push_back(i);
    }
    shuffle(idx.begin(),idx.end(),rng);
    int k=idx.empty()?0:1+ran(idx.size());
    if(k==0 && (a+1)%n==b)return false;
    int x=2*a+1;
    for(int h=0;h<k;++h){
        int y=2*idx[h]+ran(2);
        alt|=id(x,y);
        x=y^1;
    }
    alt|=id(x,2*b);
    if(!eq(alt^gs)||gs==alt)return false;
    req.push_back({gs,alt});return true;
 }
 bool solve(){
    if(m>=M-1)return false;
    enumerate(bit(2*N)-1,0);
    if(cnt>=C-20)return false;
    U tag=1;
    for(int i=1;i<m;++i)if(base[i]?parity(tag&base[i]):ran(2))tag|=bit(i);
    int j=0;
    lp.reset(m,cnt+1+req.size());
    lp.add(j++,goal,0);
    for(auto [a,b]:req)lp.add(j++,a,b);
    for(int i=0;i<cnt;++i)lp.add(j++,pm[i],parity(tag&pm[i])?goal:0);
    double res[M];++lpcalls;
    if(!lp.solve(res))return false;
    ++feas;
    printf("[");
    for(int i=0;i<N;++i)printf("(%d,%d,0,0),",2*i,2*i+1);
    for(int i=0;i<m;++i)printf("(%d,%d,%lld,%d),",u[i],v[i],llround(1000*res[i]),int(tag>>i&1));
    puts("]");fflush(stdout);
    return true;
 }
 bool go(){
    init();
    if(mode==0||mode==1){
        for(int i=0;i<n;++i)if(!path(i,(i+1)%n,mode==1))return false;
    }
    if(mode==2||mode==3){
        // disqualify every interval reaching the central pair from either side,
        // by passing through the opposite neighbor and some external pairs.
        for(int i=0;i<2;++i){
            vector<int> mid;
            for(int k=n;k<N;k++)if(ran(5))mid.push_back(k);
            if(mode==2||ran(2))mid.push_back(i?0:2);
            shuffle(mid.begin(),mid.end(),rng);
            int x=2*i+1;U alt=0;
            for(int k:mid){int y=2*k+ran(2);alt|=id(x,y);x=y^1;}
            alt|=id(x,2*i+2);
            if(alt==bit(i)||!eq(alt^bit(i)))return false;
            req.push_back({bit(i),alt});
        }
        if(!path(2,0))return false;
    }
    if(mode==4||mode==5){
        int i=0,j=mode==4?1:n/3,k=mode==4?2:(2*n)/3;
        if(!path(i,k-1)||!path(j,n-1)||!path(k,(j+n-1)%n))return false;
    }
    if(mode==6||mode==7){
        for(int i=0;i<n-1;++i)if(!path(i,(i+1)%n))return false;
        if(mode==7 && !path(n-1,0))return false;
    }
    if(mode==8||mode==9){
        // Competing near-matchings need not be a single alternating path.
        for(int i=0;i<n;++i){
            int a=2*i,b=2*((i+1)%n)+1;
            vector<int> vs;
            for(int u=0;u<2*N;++u)if(u!=a&&u!=b)vs.push_back(u);
            shuffle(vs.begin(),vs.end(),rng);
            U alt=0;
            for(int j=0;j<(int)vs.size();j+=2)alt|=id(vs[j],vs[j+1]);
            if(alt==bit(i)||!eq(alt^bit(i)))return false;
            req.push_back({bit(i),alt});
        }
    }
    return solve();
 }
};
int main(int argc,char**argv){
 n=atoi(argv[1]);N=n+atoi(argv[2]);mode=atoi(argv[3]);rng.seed(atoi(argv[4]));
 for(int iter=0;iter<atoi(argv[5]);++iter){Test x;attempts++;x.go();if(feas>=300)break;}
 fprintf(stderr,"n=%d N=%d mode=%d attempted=%ld lp=%ld feasible=%ld\n",n,N,mode,attempts,lpcalls,feas);
}
