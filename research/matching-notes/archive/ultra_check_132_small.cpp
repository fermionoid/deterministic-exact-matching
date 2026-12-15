// stdin: D k B_0 ... B_{D-1} per record.
// Enumerate every possible complement in A by the distinct binary choices
// of singles (kept) and dimers (deleted); handle a dimer crossing zero separately.
#include <algorithm>
#include <iostream>
#include <vector>
#include <array>
#include <cassert>
#include <cstdint>
using namespace std;
using U=uint64_t;
int D,k,B[64],pos[64];
long long all,total;
U full;
vector<U> answer;
void check(U s){
   ++all;
   // Traverse selected indices in B and literally inspect all circular gaps.
   int first=-1,last=-1;
   for(int j=0;j<D;++j)if(s>>B[j]&1){
      if(first<0)first=j;
      else if(!((j-last)&1))return;
      last=j;
   }
   if(!((first+D-last)&1))return;
   ++total;
   if(total<=6)answer.push_back(s);
}
void visit(int i,int stop,int left,U s){
   if(!left){check(s);return;}
   for(int j=i;j<=stop-2*left;++j)
       visit(j+2,stop,left-1,s^(3ULL<<j));
}
int main(){
   while(cin>>D>>k){
      assert(D%2 && k%2 && D<64 && k>0 && k<D);
      U mask=0;
      for(int j=0;j<D;++j){
         cin>>B[j];assert(0<=B[j]&&B[j]<D);pos[B[j]]=j;mask|=1ULL<<B[j];
      }
      full=(1ULL<<D)-1;assert(mask==full);
      total=all=0;answer.clear();
      visit(0,D,(D-k)/2,full);
      visit(1,D-1,(D-k)/2-1,full^1ULL^(1ULL<<(D-1)));
      cout<<D<<" "<<k<<" "<<all<<" "<<total;
      if(total==6){
         U fixed=full;for(U s:answer)fixed&=s;
         cout<<" fixed "<<__builtin_popcountll(fixed)<<" {";
         for(int j=0;j<D;++j)if(fixed>>j&1)cout<<" "<<j;
         cout<<" }";
         for(U s:answer){
            int sign=1;
            for(int i=0;i<D;++i)if(s>>i&1)
               for(int j=i+1;j<D;++j)if((s>>j&1)&&pos[i]>pos[j])sign=-sign;
            cout<<" ("<<sign;
            for(int i=0;i<D;++i)if((s&~fixed)>>i&1)cout<<","<<i;
            cout<<")";
         }
      }
      cout<<endl;
   }
}

