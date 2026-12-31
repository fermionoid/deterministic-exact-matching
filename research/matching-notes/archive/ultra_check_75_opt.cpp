#include <algorithm>
#include <vector>
#include <iostream>
#include <random>
#include <numeric>
#include <cstdlib>
using namespace std;
using Edge=pair<int,int>;
using List=vector<Edge>;
int m,k;
mt19937 rng(7505);
int rd(int x){return rng()%x;}
int permu[20], rot[4096],bits2[20][20][4096],cnt[20][20], masks[4096],len;
bool reachable(const List& A){
 int p[20]={};
 for(int i=0;i<m;i++) p[i]=1<<i;
 for(auto [i,j]:A)p[j]|=p[i];
 for(int i=0;i<m;i++) if(!(p[permu[i]]>>i&1))return false;
 return true;
}
void setup(){
 len=0;
 for(int s=0;s<1<<m;s++) if(__builtin_popcount(s)==k){
   masks[len++]=s;
   for(int i=0;i<m;i++) if(s>>i&1)
    for(int j=0;j<m;j++) if(!(s>>j&1))bits2[i][j][cnt[i][j]++]=s;
 }
}
void update(){
 for(int a=0;a<len;a++){
   int s=masks[a],r=0;
   for(int i=0;i<m;i++) if(s>>i&1)r|=1<<permu[i];
   rot[a]=r;
 }
}
int score(const List& A, int limit){
 unsigned long long table[4096];
 int score=0;
 for(int start=0;start<len;start+=64){
   fill_n(table,1<<m,0ULL);
   for(int i=start;i<min(len,start+64);i++)table[masks[i]]=1ULL<<(i-start);
   for(auto [a,b]:A){
     int x=(1<<a)|(1<<b);
     for(int j=0;j<cnt[a][b];j++){
       int s=bits2[a][b][j];
       table[s^x]|=table[s];
     }
   }
   for(int i=start;i<min(len,start+64);i++)score+=(table[rot[i]]>>(i-start))&1;
   if(score>limit)return score;
 }
 return score;
}
Edge randEdge(){
 int a=rd(m),b=rd(m-1);
 return {a,b+(b>=a)};
}
void minimize(List& A){
 for(int i=A.size()-1;i>=0;i--){
  auto t=A[i];
  A.erase(A.begin()+i);
  if(!reachable(A)) A.insert(A.begin()+i,t);
 }
}
int main(int argc,char**argv){
 m=atoi(argv[1]);k=atoi(argv[2]); setup();int best=len;
 for(int z=0;z<atoi(argv[3]);z++){
    iota(permu,permu+m,0);
    if(z%3)rotate(permu,permu+1,permu+m);
    else shuffle(permu,permu+m,rng);
    update();
    List A;
    while(!reachable(A))A.push_back(randEdge());
    minimize(A);
    int s=score(A,len);
    for(int t=0;t<500;t++){
       if(s<best){
         best=s;cout<<m<<" "<<k<<" best="<<s<<" round="<<z<<" perm";
         for(int i=0;i<m;i++)cout<<" "<<permu[i];
         for(auto [u,v]:A)cout<<" ("<<u<<","<<v<<")";
         cout<<endl;if(!s)return 0;
       }
       if(A.empty())break;
       List B=A;
       for(int a=0,work=1+rd(4);a<work;a++){
         int mode=rd(6);
         if(mode<=1)swap(B[rd(B.size())],B[rd(B.size())]);
         else if(mode==2)B[rd(B.size())]=randEdge();
         else B.insert(B.begin()+rd(B.size()+1),randEdge());
       }
       if(!reachable(B))continue;
       minimize(B);
       int limit=s+(rd(15)==0?3:0);
       int b=score(B,limit);
       if(b<=limit){s=b;A=B;}
    }
 }
}
