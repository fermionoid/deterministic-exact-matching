// Empty-bigon reduction closure, signed arrival words. No scripts from third parties.
#include <algorithm>
#include <iostream>
#include <cassert>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
#include <cstdlib>
#include <random>
#include <cmath>
using namespace std;
static constexpr int M=124,INF=999;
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
    bool mixed=true;
    int sols=0;
    void enumerate(int v,int s,int k){
        if(!mixed || dist[s][v]>k || taken[v])return;
        taken[v]=true;
        if(v==Y && s==1){
            sols++;
            for(int i=1;i<n;++i)
                if(abs(B[i+1]-B[i])==1 && taken[B[i]]==taken[B[i+1]])mixed=false;
        }
        else if(v!=Y){
            enumerate(next(v,s,-1),1-s,k-1);
            enumerate(next(v,s,1),1-s,k-1);
        }
        taken[v]=false;
    }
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
mt19937 gen(598347);
long long tries,valid,ext,mu,fail;
double bestRatio=0;
void test(const word& w){
    int n=w.size();
    ++valid;
    Problem p;
    int g=p.calc(w,n-2);
    if(g>=n-1 || g==1)return;
    p.enumerate(n,1,g);
    if(!p.mixed)return;
    assert(p.sols);++ext;
    int total=0,good=0;
    for(int i=0;i<n-1;i++)if(abs(lab(w[i])-lab(w[i+1]))==1){
        total++;
        if(Problem{}.calc(cut(w,i),g)<=g)good++;
    }
    bool news=double(n)/g>bestRatio;
    if(!good && fail++<6)news=true;
    if(p.sols>1 && mu++<6)news=true;
    if(news){
        bestRatio=max(bestRatio,double(n)/g);
        cout<<"n g count good total "<<n<<" "<<g<<" "<<p.sols<<" "<<good<<" "<<total<<" word";
        for(char i:w)cout<<" "<<ent(i);cout<<endl;
    }
}
void bands(int n,int *cuts,int k,int offset,int tail){
    ++tries;
    int N=2*n+1;int a[2*M+2];int last=0;
    for(int j=0;j<k;j++){
        int h=cuts[j]-last;
        for(int t=0;t<h;t++){
            int x=(2*last+t+offset)%(2*n);
            int y=(2*cuts[j]-t-1+offset)%(2*n);
            x+=(x>=tail);y+=(y>=tail);
            a[x]=y;a[y]=x;
        }
        last=cuts[j];
    }
    word w;
    int z=0;
    while(z!=tail){
        int b=a[z];
        w.push_back(char(b>n?b-N:b));z=N-b;
    }
    if(w.size()==n)test(w);
}
int main(int argc,char**argv){
    if(argc>1 && atoi(argv[1])==-3){
        for(int t=2;t<=9;t++){
            int m=t*(t+3);word src;
            for(int r=1;r<=t;++r){
                src.push_back(char(2*t+1-r));
                for(int j=t;j>=r;--j)src.push_back(char(m+1-j*j+j-r));
                for(int j=r;j<=t;++j)src.push_back(char(-m+j*j+j-r));
                src.push_back(char(-r));
            }
            unordered_set<word> seen{src};
            for(int it=0;it<2*t+2&&!seen.empty();it++){
                unordered_set<word> nxt;
                for(auto& w:seen){
                    if(w.size()<3)continue;
                    test(w);++tries;
                    for(int i=0;i+1<int(w.size());i++)if(lens(w,i))nxt.insert(cut(w,i));
                }
                if(nxt.size()>400000)break;
                seen.swap(nxt);
            }
            cout<<"t tries valid extreme nonunique unsafe "<<t<<" "<<tries<<" "<<valid<<" "<<ext<<" "<<mu<<" "<<fail<<endl;
        }
        return 0;
    }
    if(argc>1 && atoi(argv[1])==-2){
        for(int m=3;m<=80;m++)for(int s=2;s<=m;s++){
            if(gcd(s,2*m+1)!=1)continue;
            word src;
            for(int i=1;i<=m;i++)src.push_back(char(((i*s+m)%(2*m+1))-m));
            unordered_set<word> seen{src};
            while(!seen.empty()){
                unordered_set<word> nxt;
                for(auto& w:seen){
                    if(w.size()<3)continue;
                    test(w);++tries;
                    for(int i=0;i+1<int(w.size());i++)if(lens(w,i))nxt.insert(cut(w,i));
                }
                seen.swap(nxt);
            }
        }
        cout<<"tries valid extreme nonunique unsafe "<<tries<<" "<<valid<<" "<<ext<<" "<<mu<<" "<<fail<<endl;return 0;
    }
    if(argc>1 && atoi(argv[1])==-1){
        for(int m=10;m<=M;++m){
            for(int q=5;q<=2*m/3;q+=2)for(int l=2;l<=q+2;l++){
                int a[]={m-(q-1)/2-l,m-(q-1)/2-l+1,m};
                if(a[0]<=1 || a[1]>=m)continue;
                for(int t=m+1;t<=min(2*m,m+q+2);t++)bands(m,a,3,l,t);
            }
        }
        cout<<"tries valid extreme nonunique unsafe "<<tries<<" "<<valid<<" "<<ext<<" "<<mu<<" "<<fail<<endl;return 0;
    }
    int times=(argc>1?atoi(argv[1]):2000000);
    for(int rep=0;rep<times;rep++){
        int n=10+gen()%45;
        if(rep%4==0)n=10+gen()%15;
        int k=2+gen()%5;
        int a[16];
        for(int i=0;i<k-1;++i)a[i]=1+gen()%(n-1);
        a[k-1]=n;
        sort(a,a+k);
        int offset=gen()%(2*n),tail=1+gen()%(2*n);
        bands(n,a,k,offset,tail);
    }
    cout<<"tries valid extreme nonunique unsafe "<<tries<<" "<<valid<<" "<<ext<<" "<<mu<<" "<<fail<<endl;
}
