// All uncolored 6 by 6 binary patterns. Anchor a supported cell in column 0.
// Test the induced 5 by 5 minor at lambda=-2^i and then extend surviving patterns.
#include <iostream>
#include <array>
#include <cstdint>
#include <cstdlib>
using namespace std;
using L=long long;
const int P=1000000007;
int row[6],A[6][6],B[6][6];
int pivot;
L checked,anchor,candidates;
int power(L a,int k){L x=1;for(;k;--k)x=x*a%P;return x;}
int sol[6][32][32];
int masks[6];
struct Item{int val[32]={};int support[32]={};};
int cofactor(int V[][6],int blocked){
    Item d;d.val[0]=1;
    for(int i=0;i<6;i++)if(i!=blocked){
        Item s;
        for(int z=0;z<32;z++)if(d.val[z])
            for(int e=masks[i]&~z;e;e&=e-1){
                int x=e&-e;
                int sign=__builtin_parity(z&(-x))?-1:1;
                s.val[z|x]=(s.val[z|x]+sign*L(d.val[z])*V[i][__builtin_ctz(x)])%P;
            }
        d=s;
    }
    return d.val[31];
}
void extend(){
    anchor++;
    for(int g=0;g<32;g++){
        masks[pivot]=g;int v[6]={},w[6]={};
        for(int i=0;i<6;i++){
            int sign=(i&1)?-1:1;
            v[i]=sign*cofactor(A,i);w[i]=sign*cofactor(B,i);
        }
        for(int h=1;h<64;h++)if(h>>pivot&1){
            L x=0,y=0;
            for(int j=h;j;j&=j-1){
                int a=__builtin_ctz(j);x+=v[a];y+=w[a];
            }
            candidates++;
            if(!(x%P)&&!(y%P)){
                cout<<"candidate ";
                for(int i=0;i<6;i++)cout<<((masks[i]<<1)|(h>>i&1))<<" ";
                cout<<endl;exit(0);
            }
        }
    }
}
void rec(int r,Item &d){
    int i=row[r];
    for(int u=1;u<32;u++){
        masks[i]=u;
        if(r==4){
            L value=0;bool present=false;
            for(int e=u;e;e&=e-1){
                int x=e&-e;
                int z=31^x;
                if(!d.support[z])continue;
                present=true;
                value+=L(d.val[z])*sol[i][z][__builtin_ctz(x)];
                if(value>(L)6*P*P||value<-(L)6*P*P)value%=P;
            }
            if(present){checked++;if(!(value%P))extend();}
            continue;
        }
        Item s;
        for(int z=0;z<32;z++)if(d.support[z])
            for(int e=u&~z;e;e&=e-1){
                int x=e&-e;
                s.support[z|x]=1;
                s.val[z|x]=(s.val[z|x]+L(d.val[z])*sol[i][z][__builtin_ctz(x)])%P;
            }
        rec(r+1,s);
    }
}
int main(){
    for(pivot=0;pivot<6;pivot++){
        checked=anchor=candidates=0;
        int t=0;
        for(int i=0;i<6;i++){
            if(i!=pivot)row[t++]=i;
            for(int j=0;j<5;j++){
                A[i][j]=power(5468317+(1<<i),j+1);B[i][j]=power(492739+(1<<i),j+1);
                for(int z=0;z<32;z++)
                    sol[i][z][j]=(__builtin_parity(z>>j)?-1:1)*power(P+(1<<i)-(1<<pivot),j);
            }
        }
        Item d;d.support[0]=d.val[0]=1;rec(0,d);
        cout<<"pivot "<<pivot<<" minor patterns "<<checked<<" survivors "<<anchor<<" extensions "<<candidates<<endl;
    }
}
