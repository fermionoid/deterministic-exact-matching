/* Search for lost diagonal evaluations in the paired-ridges construction.
   The 64-bit computation is modulo 2^64 except for exact division, so fully
   recheck any output with the integer implementation. */
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>

using namespace std;
using W = __int128_t;
constexpr int N=32;
using Vec=array<int,N>;
using Mat=array<array<W,N>,N>;
int n, m;

int scan(const Vec& pi, bool randomize=false){
    int P[N]={}, Q[N]={}, which[N]={};
    for(int i=1;i<n;i+=2){
        P[i]=i+1; P[i+1]=i;
        Q[pi[i]]=pi[i+1]; Q[pi[i+1]]=pi[i];
    }
    bool seen[N]={};
    int j=0;
    for (int v=1;v<n;v++) if(!seen[v]){
        int h=0,w=v;
        do {
            seen[w]=seen[P[w]]=true;
            h++;
            w=Q[P[w]];
        }while(w!=v);
        which[v]=which[P[v]]=h*(++j);
    }
    int to[N][2];
    W ed[N][2], weights[N];
    for(int i=0;i<n;i++){
        int v=pi[i], w=pi[(i+1)%n];
        to[v][0]=w;
        to[w][1]=v;
        weights[i]=randomize? W(1+(i*17+7)%31):W(1);
    }
    Mat H{},G{},R{};
    int neighbors[N][4];
    for (int i=0;i<n;i++) {
        for(int b=0;b<2;b++){
            int k=(i+(b?n-1:1))%n;
            W a=W(b?-1:1)*weights[k];
            if(!randomize && P[i]==k && i) a*=W(1)<<which[i];
            H[i][to[k][0]]+=a;
            H[i][to[k][1]]-=a;
            neighbors[i][2*b]=to[k][0];neighbors[i][2*b+1]=to[k][1];
        }
        sort(neighbors[i],neighbors[i]+4);
    }
    W c=1;
    int mask=0;
    for(int d=1;d<=m;d++){
        W total=0;
        bool zero=true;
        for(int i=0;i<n;i++){
            for(int l=0;l<n;l++) R[i][l]=-c*H[i][l];
            if(d>1){
                for(int h=0;h<4;h++) if(h==0 || neighbors[i][h]!=neighbors[i][h-1]){
                    int k=neighbors[i][h];
                    W a=H[i][k]*weights[k];
                    for(int l=0;l<n;l++) R[i][l]+=a*G[k][l];
                }
            }
            total+=R[i][i]*weights[i];
            zero=zero && !R[i][i];
        }
        if(zero)mask|=1<<d;
        c=total/(2*d);
        swap(R,G);
    }
    return mask;
}

int main(int argc,char** argv){
    n=atoi(argv[1]); m=n/2; int steps=atoi(argv[2]);
    if(n>N || n%2==0 || n<3) return 1;
    Vec pi{};iota(pi.begin(),pi.end(),0);
    mt19937_64 rng(120+steps);
    int hits=0, cnt=0;
    do{
        if(steps>0)shuffle(pi.begin()+1,pi.begin()+n,rng);
        if(pi[1]>pi[n-1])continue;
        cnt++;
        int mask=scan(pi);
        if(mask && (mask&~scan(pi,true))){
            printf("%d %d",n,mask&~scan(pi,true));
            for(int i=0;i<n;i++)printf(" %d",pi[i]);
            printf("\n");fflush(stdout);
            if(++hits>19)break;
        }
    }while(steps>0? cnt<steps: next_permutation(pi.begin()+1,pi.begin()+n));
    fprintf(stderr,"searched %d, hits %d\n",cnt,hits);
}
