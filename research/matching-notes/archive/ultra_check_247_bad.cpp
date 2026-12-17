// Enumerate old chosen multisets and all terminal residue obstructions.
// Positive and negative tail steps need not be actual short cycles here.
#include <algorithm>
#include <cstdlib>
#include <bitset>

#include <iostream>
#include <vector>
#include <cassert>
using namespace std;
const int S=10,RAD=2*S*S;
using Bits=bitset<2*RAD+1>;
int s,d,miss; Bits forbid,hidden,win;
vector<int> a;
long long visits,bad,fullbad,prioritybad;

Bits shift_by(Bits val,int j){return j>0?val<<j:val>>-j;}
// Necessary condition for a bad run when taking a largest |a| expanding
// step, ties positive first. Every future selected step and the two
// opposite-sign residual steps are already available at every prefix.
bool priority_fails(int p,int q,int sign) {
   vector<int> pool;
   for(int y:a)pool.push_back(sign*y);
   if(sign<0)swap(p,q);
   Bits A; A.set(RAD);
   while(!pool.empty()){
      int best=0;
      for(int x=s;x>0 && !best;--x)for(int t:{x,-x}){
         if(t!=p && t!=-q && find(pool.begin(),pool.end(),t)==pool.end())continue;
         if((shift_by(A&win,t)&win&~A).any()){best=t;break;}
      }
      auto it=find(pool.begin(),pool.end(),best);
      if(it==pool.end())return false;
      pool.erase(it); A|=shift_by(A,best);
   }
   return true;
}
void show(const char *kind){
 cout<<"s="<<s<<" d="<<d<<" e="<<miss<<" "<<kind;
 for(auto v:a)cout<<" "<<v;
 cout<<"\n"<<flush;
}
// Use sign reversal to require a hidden witness of positive sum.
void dfs(Bits A,int low){
 ++visits;
 if((A&hidden).any()){
    Bits B=win&A;
    if(((B^(B<<d))&win&(win<<d)).none()){
       bad++;
       for(int p=d;p<=s;p+=d)for(int q=d;q<=s;q+=d){
          if(priority_fails(p,q,1)||priority_fails(p,q,-1)){
             ++prioritybad;show("priority");
          }
       }
       if((((A<<d)|(A>>d))&win&~A).none()){
         fullbad++;
         show("A");
       }
    }
 }
 if(int(a.size())>=2*s-int(forbid.count()))return;
 for(int j=low;j<=s;j++){
   if(!j)continue;
   Bits N=A|shift_by(A,j);
   if((N&forbid).any())continue;
   a.push_back(j);
   dfs(N,j);
   a.pop_back();
 }
}
int main(int argc,char**argv){
 int begin=2,end=S; if(argc==3){ begin=atoi(argv[1]);end=atoi(argv[2]); }
 assert(2<=begin&&begin<=end&&end<=S);
 for(s=begin;s<=end;s++){
   visits=bad=fullbad=prioritybad=0;

   win.reset();
   for(int j=-s;j<=s;j++)win[RAD+j]=true;
   for(d=2;d<=s;d++)for(miss=1;miss<d;miss++){
     forbid.reset();hidden.reset();
     for(int j=-s;j<=s;j++)if((j-miss)%d==0)forbid[RAD+j]=true;
     for(int j=s+1;j<=2*s*s;j++)if((j-miss)%d==0)hidden[RAD+j]=true;
     Bits A;A.set(RAD);dfs(A,-s);
   }
   cout<<"s="<<s<<" visits="<<visits<<" R="<<bad<<" A="<<fullbad<<" priority="<<prioritybad<<"\n"<<flush;
 }
}
