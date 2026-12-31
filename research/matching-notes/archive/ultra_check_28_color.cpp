// Every colored 5-by-5 pattern at q=2. A surviving row i in column 0
// needs a nonempty cofactor level vanishing at lambda=-2^i.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
using L=long long;
using U=uint32_t;
const L P=1000000007;
using Row=array<U,5>;
struct Lookup{
    L sums[2][4096]={};
    void init(int i,L lambda,bool special){
        array<int,4> p={0,1,2,3};
        int t=0;
        do{
            L v=1;
            int h=0;
            for(int r=0;r<5;r++)if(r!=i){
                for(int j=0;j<p[h]+(!special);j++)v=v*(lambda+(1<<r))%P;
                for(int j=0;j<h;j++)if(p[j]>p[h])v=-v;
                ++h;
            }
            if(i&1)v=-v;
            sums[t/12][1<<(t%12)]=v;
            t++;
        }while(next_permutation(p.begin(),p.end()));
        for(int a=0;a<2;a++)for(int j=1;j<4096;j++)if(j&(j-1))
            sums[a][j]=sums[a][j&(j-1)]+sums[a][j&-j];
    }
    L value(U mask)const{return sums[0][mask&4095]+sums[1][mask>>12];}
};
Lookup spec[5],e1[5],e2[5];
U col[4][4],tint[4][81][2];
int rows[5];
L countA,countB,countH;
const Row start={0xffffff,0,0,0,0};
Row extend(int h,int code,const Row& in){
    Row out;
    auto c=tint[h][code];
    out[0]=in[0]&c[0];
    for(int j=1;j<5;j++)out[j]=(in[j]&c[0])|(in[j-1]&c[1]);
    return out;
}
Row cofac(int i){
    Row x=start;
    int h=0;
    for(int j=0;j<5;j++)if(j!=i)x=extend(h++,rows[j],x);
    return x;
}
struct Option{L x,y;int red;};
Option avail[5][2];int how[5],chosen[5];
void select0(int j,int t,L x,L y){
    if(j==5){
        countH++;
        if(x%P||y%P)return;
        cout<<"candidate t="<<t<<endl;
        for(int i=0;i<5;i++){
            int c=rows[i];cout<<chosen[i]+1;
            for(int k=0;k<4;k++){cout<<c%3;c/=3;}
            cout<<endl;
        }
        exit(0);
    }
    chosen[j]=-1;select0(j+1,t,x,y);
    for(int l=0;l<how[j];l++){
        auto p=avail[j][l];
        chosen[j]=p.red;
        select0(j+1,t,x+p.x,y+p.y);
    }
}
void complete(int i,Row C,int k){
    countA++;
    L a=e1[i].value(C[k]),b=e2[i].value(C[k]);
    for(int r=i;r>=0;r--)chosen[r]=-1;
    for(rows[i]=0;rows[i]<=80;rows[i]++){
        Row others[5];
        for(int r=i+1;r<5;r++)others[r]=cofac(r);
        for(int z=0;z<2;z++){
            chosen[i]=z;
            int t=k+z;
            for(int j=i+1;j<5;j++){
                how[j]=0;
                for(int l=0;l<2;l++)if(t>=l&&t-l<=4){
                    U m=others[j][t-l];
                    if(m&&spec[j].value(m)==0)avail[j][how[j]++]={e1[j].value(m),e2[j].value(m),l};
                }
            }
            select0(i+1,t,a,b);
        }
    }
}
void visit(int i,int h,Row x){
    int row=h+(i<=h);
    for(int u=1;u<=80;u++){
        rows[row]=u;
        Row y=extend(h,u,x);
        if(h<3)visit(i,h+1,y);
        else for(int k=0;k<=4;k++)if(y[k]){
            countB++;
            if(spec[i].value(y[k])==0)complete(i,y,k);
        }
    }
}
int main(){
    int t=0;array<int,4> p={0,1,2,3};
    do{for(int j=0;j<4;j++)col[j][p[j]]|=1<<t;t++;}while(next_permutation(p.begin(),p.end()));
    for(int j=0;j<4;j++)for(int u=1;u<=80;u++){
        int v=u;
        for(int k=0;k<4;k++){
            int c=v%3;v/=3;
            if(c)tint[j][u][c-1]|=col[j][k];
        }
    }
    for(int i=0;i<5;i++){
        spec[i].init(i,-(1<<i),true);
        e1[i].init(i,547955,false);e2[i].init(i,37283941,false);
    }
    for(int i=0;i<5;i++){
        countA=countB=countH=0;
        visit(i,0,start);
        cout<<i<<" cofactor levels "<<countB<<" zero "<<countA<<" completions "<<countH<<endl;
    }
}
