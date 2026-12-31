#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <random>
#include <iostream>
#include <cstdint>
using namespace std;
const int mx=48;
int n,k,V[mx],C[mx],I[mx],J[mx],off[mx],X[mx],S[mx],F;
int pop(int v){return __builtin_popcount(v);}
int lb(int v){return __builtin_ctz(v);}
int pc(uint64_t v){return __builtin_popcountll(v);}
uint64_t M[mx],bits[mx],P;
bool checkK(bool strict){
    for(int a=0;a<k;a++){
        int start=off[a],length=off[a+1]-start;
        for(int i=0;i<length;i++){
            int T=0,s=0;
            for(int d=0;d<length;d++){
                int h=start+(i+d)%length;
                T^=1<<V[h];s+=C[h];
                int r=pop(T);
                if(abs(s)>r || (strict&&abs(s)==r&&d+1>r&&2*n-d-1>r))return false;
            }
            if(s)return false;
        }
    }
    return true;
}
bool occ(uint64_t m){
    for(int i=0;i<k;i++){
        uint64_t t=m&bits[i];
        if(!t)continue;
        if(pc(t)!=2*pc(t&P))return false;
        bool prev=(t&-t)&P;
        while(t&=t-1){
            bool now=(t&-t)&P;
            if(now==prev)return false;
            prev=now;
        }
    }
    return true;
}
vector<int> A[mx];
int z[1<<21],stamp=0;
vector<int> sols;
bool dfs(int todo){
    if(!todo)return true;
    if(z[todo]==stamp)return false;
    z[todo]=stamp;
    for(int s:A[lb(todo)])if((s&todo)==s&&dfs(todo^s)){
        sols.push_back(s);return true;
    }
    return false;
}
bool solve(){
    stamp++;
    sols.clear();
    for(int i=0;i<n;i++)A[i].clear();
    uint64_t Q=0;
    for(int s=1;s<=F;s++){
        int t=s^(s>>1);
        Q^=M[lb(s)];
        if(occ(Q))A[lb(t)].push_back(t);
    }
    return dfs(F);
}
void printall(){
    printf("n=%d k=%d\n",n,k);
    for(int a=0;a<k;a++){
        for(int i=off[a];i<off[a+1];i++)printf("%c%d ",C[i]==1?'+':'-',V[i]);
        printf("\n");
    }
    for(int i=0;i<n;i++){
        printf("groups %d:",i);
        for(int s:A[i])printf(" %d",s);
        printf("\n");
    }
    fflush(stdout);
}
void setup(){
    P=0;
    fill(M,M+n,0);
    for(int a=0;a<k;a++){
        bits[a]=(1ull<<off[a+1])-(1ull<<off[a]);
        for(int j=off[a];j<off[a+1];j++){
            if(C[j]==1)P|=1ull<<j;
            int h=V[j];
            if(M[h])J[h]=j;else I[h]=j;
            M[h]|=1ull<<j;
        }
    }
}
int main(int argc,char** argv){
    int seed=argc>1?atoi(argv[1]):81;
    k=argc>2?atoi(argv[2]):2;
    int budget=argc>3?atoi(argv[3]):600000;
    int maxn=argc>4?atoi(argv[4]):13;
    int mode=argc>5?atoi(argv[5]):0;
    mt19937 rng(seed);
    for(n=max(4,k+1);n<=maxn;n++){
        int a=0,b=0,d=0;
        F=(1<<n)-1;
        for(int t=0;t<budget;t++){
            for(int i=0;i<2*n;i++){V[i]=i/2;C[i]=i%2?1:-1;}
            off[0]=0;
            for(int i=0;i<k;i++)off[i+1]=2;
            for(int i=0;i<n-k;i++)off[rng()%k+1]+=2;
            for(int i=0;i<k;i++)off[i+1]+=off[i];
            if(mode==1&&k==2){
                int t0=off[1]/2,t1=n-t0;
                int r=2*(rng()%(min(t0,t1)/2+1));
                if(r<4)continue;
                int j=0;
                for(int x=0;x<2*n;x+=2)C[x]=C[x+1]=x%4==0?1:-1;
                int idx=0;
                for(int side=0;side<2;side++){
                    j=off[side];
                    for(int i=0;i<r;i++){V[j]=i;C[j++]=1;}
                    int m=(off[side+1]-j)/2;
                    if(m%2!=(r/2)%2){j=-1;break;}
                    while(j<off[side+1]){
                        int c=j<off[side]+r+(m-r/2)?1:-1;
                        C[j]=C[j+1]=c;
                        V[j]=V[j+1]=r+idx++;
                        j+=2;
                    }
                }
                if(j<0)continue;
                for(int s=0;s<2;s++)for(int i=off[s]+1;i<off[s+1];i++){
                    int j=off[s]+rng()%(i+1-off[s]);
                    swap(V[i],V[j]);swap(C[i],C[j]);
                }
            }else{
                shuffle(V,V+2*n,rng);
                for(int i=0;i<k;i++)shuffle(C+off[i],C+off[i+1],rng);
            }
            if(!checkK(false))continue;
            a++;
            setup();
            if(checkK(true))b++;
            if(!solve()){printall();return 0;}
            d+=sols.size()>1;
        }
        printf("%d n%d %d strict %d nontriv %d\n",k,n,a,b,d);fflush(stdout);
    }
}
