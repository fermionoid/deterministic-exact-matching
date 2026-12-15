// Check every odd D <= 11 up to dihedral symmetries of both orders.
#include <iostream>
#include <algorithm>
#include <numeric>
using namespace std;
int n,p[15],posi[15],neg[2048],kval[2048],image[2048];

bool canonical(){
   for(int a=0;a<n;a++)posi[p[a]]=a;
   for(int base=0;base<n;base++)for(int sign:{-1,1})for(int way:{-1,1}){
       int j=posi[base];
       for(int i=1;i<n;i++){
           j=(j+way+n)%n;
           int v=((p[j]-base)*sign+n)%n;
           if(v<p[i])return false;
           if(v>p[i])break;
       }
   }
   return true;
}
int main(){
   for(n=3;n<=11;n+=2){
       iota(p,p+n,0);
       for(int mask=1;mask<1<<n;mask++){
           int len=__builtin_popcount(mask);
           if(!(len&1))continue;
           int negative=0,par=0;
           for(int i=0;i<n;i++)if(mask>>i&1){
               if((i&1)!=par)negative|=1<<i;
               par^=1;
           }
           int k=len-2*__builtin_popcount(negative);
           if(k<0){k=-k;negative^=mask;}
           neg[mask]=negative;kval[mask]=k;
       }
       int total[2]={},bad[2]={},badone[2]={};
       do{
           if(p[1]>p[n-1] || !canonical())continue;
           int clean=1;
           for(int i=0;i<n;i++){
               int d=(p[(i+1)%n]-p[i]+n)%n;
               if(d==1||d==n-1)clean=0;
           }
           total[clean]++;
           int pos=0,sgn=0,one=0;
           for(int mask=1;mask<1<<n;mask++){
               image[mask]=image[mask&(mask-1)] | (1<<p[__builtin_ctz(mask)]);
               if(!(__builtin_popcount(mask)&1))continue;
               if(neg[image[mask]]!=image[neg[mask]])continue;
               int bit=1<<kval[mask];
               sgn|=bit;
               if(neg[mask]==0)pos|=bit;
               if(__builtin_popcount(neg[mask])==1)one|=bit;
           }
           if(sgn&~pos){
               if(!bad[clean]){cout<<"first D="<<n<<" clean="<<clean<<" k="<<__builtin_ctz(sgn&~pos)<<" B=";
                   for(int i=0;i<n;i++)cout<<p[i]<<" ";cout<<endl;}
               bad[clean]++;
           }
           if(one&~pos)badone[clean]++;
       }while(next_permutation(p+1,p+n));
       for(int b:{0,1})cout<<"D="<<n<<" clean="<<b<<" reps="<<total[b]<<" any="<<bad[b]<<" one="<<badone[b]<<endl;
   }
}
