// Enumerate greedy traces projected onto chosen items and a permanently
// available opposite pair p,-q.  Stop on a missing residue represented
// outside, even if the other items in the true graph might not fill its gap.
#include <iostream>
#include <cstdint>
#include <numeric>
#include <cstdlib>
#include <cassert>
#include <bitset>
using namespace std;
using U=uint64_t;
const int S=25, RAD=2*S*S;
using Bits=bitset<2*RAD+1>;
bool balance;
int s,g,p,q,order[2*S],tracev[2*S];
U pos[S+1],neg[S+1],win,allg;
long long visited;
U rot(U v,int a){
 a=(a%g+g)%g;
 return ((v<<a)|(v>>(g-a)))&allg;
}
U residues(U v){
 U r=0;while(v){r|=v;v>>=g;}return r&allg;
}
void search(Bits A,U r,U ars,U ban,int depth,int sum){
 ++visited;
 U rs=residues(r);
 if(rs==allg)return;
 U active=0;
 for(int j=0;j<2*s;j++){
   int a=order[j]; U moved=a>0?(r<<a):(r>>-a);
   if((moved&win&~r)!=0)active|=U(1)<<j;
 }
 if(!(active&(pos[p]|neg[q])) && (ars&~rs)){
   cout<<"possible obstruction s="<<s<<" p="<<p<<" q="<<q<<" g="<<g<<" trace ";
   for(int j=0;j<depth;j++) cout<<tracev[j]<<" ";
   cout<<"\n"<<flush;
 }
 U options=active&~ban;
 while(options){
   int j=__builtin_ctzll(options);
   if(balance&&sum>0&&!(j&1)&&(options&(U(1)<<(j+1))))++j;
   int a=order[j];
   tracev[depth]=a;
   U mask=(U(1)<<j)-1;
   if(balance&&sum>0)mask^=U(1)<<(j^1);
   if(active&mask&(pos[p]|neg[q]))break;
   Bits B=A|(a>0?A<<a:A>>-a);
   U r2=((B>>(RAD-s))&Bits(win)).to_ullong();
   search(B,r2,ars|rot(ars,a),ban|(mask&active),depth+1,sum+a);
   options&=~(U(1)<<j);
 }
}
int main(int argc,char**argv){
 assert(argc==3||argc==4);balance=argc==4;
 int from=atoi(argv[1]),to=atoi(argv[2]);assert(from>1&&to<=S);
 for(s=from;s<=to;s++){
    win=(U(1)<<(2*s+1))-1;
    visited=0;
    for(int j=1;j<=s;j++){
       int i=2*(s-j);order[i]=j;order[i+1]=-j;
       pos[j]=U(1)<<i;neg[j]=U(1)<<(i+1);
    }
    for(p=2;p<=s;p++)for(q=2;q<=s;q++){
       g=gcd(p,q); if(g==1)continue;
       allg=(U(1)<<g)-1;
       Bits A;A.set(RAD);
       search(A,U(1)<<s,U(1)<<(s%g),0,0,0);
    }
    cout<<s<<" "<<visited<<"\n"<<flush;
 }
}
