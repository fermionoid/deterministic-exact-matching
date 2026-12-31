// Distinct signed permutation supports of individual red levels on a 4 by 4 block.
#include <vector>
#include <iostream>
#include <unordered_set>
#include <unordered_map>
#include <algorithm>
#include <numeric>
#include <array>
#include <cstdint>
using namespace std;
using U=uint32_t;using L=uint64_t;
constexpr int P=1000000007;
using Perm=array<int,4>;
vector<Perm> perm;
int signs[24];
U id[4][4];
U live(int r,int mask){U t=0;for(int j=0;j<4;j++)if(mask>>j&1)t|=id[r][j];return t;}
unordered_set<L> pairs;
unordered_set<U> sets;
void rec(int r,U a[]){
 if(r==4){
   for(int j=0;j<5;j++)if(a[j]){
     sets.insert(a[j]);
     for(int k=j+1;k<5;k++)if(a[k])pairs.insert((L(a[j])<<32)|a[k]);
   }
   return;
 }
 U b[6]={};
 for(int all=1;all<16;all++){
   U act=live(r,all),used=0;
   for(int j=0;j<=r;j++)used|=a[j];
   if(!(act&used))continue;
   for(int red=all;;red=(red-1)&all){
     U v=live(r,red),u=act^v;
     for(int j=0;j<=r+1;j++)b[j]=(a[j]&u)|(j?a[j-1]&v:0);
     rec(r+1,b);if(!red)break;
   }
 }
}
L expo(L x,int e){L a=1;for(;e;e>>=1,x=x*x%P)if(e&1)a=a*x%P;return a;}
int main(){
 Perm w={0,1,2,3};
 do {
   int i=perm.size();perm.push_back(w);
   signs[i]=1;
   for(int j=0;j<4;j++){id[j][w[j]]|=1u<<i;for(int l=0;l<j;l++)if(w[l]>w[j])signs[i]*=-1;}
 }while(next_permutation(w.begin(),w.end()));
 U a[6]={(1u<<24)-1};
 rec(0,a);
 cout<<"number of supports and support pairs "<<sets.size()<<" "<<pairs.size()<<endl;
 for(int last=3;last<=8;last++)for(int c=2;c<last;c++)for(int b=1;b<c;b++){
   int rows[4]={0,b,c,last};
   U vals[24][2];int LL[]={456852,374934};
   for(int i=0;i<24;i++)for(int j=0;j<2;j++){
     L val=signs[i]>0?1:P-1;
     for(int t=0;t<4;t++)val=val*expo(LL[j]+(1<<rows[t]),perm[i][t])%P;
     vals[i][j]=val;
   }
   unordered_map<U,array<U,2>> f;f.reserve(sets.size());
   for(U m:sets){
     L s=0,t=0;
     for(U u=m;u;u&=u-1){int x=__builtin_ctz(u);s+=vals[x][0];t+=vals[x][1];}
     if(!(s%P)&&!(t%P)){cout<<"vanishing support "<<b<<" "<<c<<" "<<last<<" "<<m<<endl;return 0;}
     f[m]={(U)(s%P),(U)(t%P)};
   }
   for(L z:pairs){
     auto x=f[z>>32],y=f[U(z)];
     if(L(x[0])*y[1]%P==L(x[1])*y[0]%P){
       cout<<"ratio found "<<b<<" "<<c<<" "<<last<<" "<<(z>>32)<<" "<<U(z)<<" "<<L(x[0])*expo(y[0],P-2)%P<<endl;
       return 0;
     }
   }
 }
}
