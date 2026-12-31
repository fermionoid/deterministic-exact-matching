// 2-opt search in a Hamilton cycle. Protected pairs need stay adjacent but may reverse.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;

constexpr int MAXD=512;
int D, A[MAXD][2],B[MAXD][2], pin[MAXD];
int order[MAXD], pos[MAXD];
bool busy[MAXD];
mt19937 rng;
void setup(){
 for(int i=0;i<D;i++){
   int u=order[i];
   pos[u]=i;
   B[u][0]=order[(i+D-1)%D];B[u][1]=order[(i+1)%D];
 }
}
const int mask=1<<1|1<<2|1<<3|1<<5;

// Count the banned alternating cycles containing B edge (begin,other).
// Skip any cycle containing a second query edge to count it just once.
int walk(int v,int other,int depth,int skip1,int skip2){
 int cnt=0;
 for(int a:A[v]){
   if(a==other){
     if((mask>>depth)&1)cnt++;
     continue;
   }
   if(depth>=5||busy[a])continue;
   busy[a]=true;
   for(int b:B[a]){
     if(b==other||busy[b]||(a==skip1&&b==skip2)||(a==skip2&&b==skip1))continue;
     busy[b]=true;
     cnt+=walk(b,other,depth+1,skip1,skip2);
     busy[b]=false;
   }
   busy[a]=false;
 }
 return cnt;
}
int cost(int i,int skip=-1){
 int x=order[i],y=order[(i+1)%D];
 busy[x]=true;
 int cnt=walk(x,y,1,skip<0?-1:order[skip],skip<0?-1:order[(skip+1)%D]);
 busy[x]=false;
 return cnt;
}
bool pinned(int i){return pin[order[i]]==order[(i+1)%D];}
void dump(int iter){
 printf("D %d iter %d\n",D,iter);
 for(int j=0;j<D;j++) printf("%d%c",order[j],j+1==D?'\n':' ');
 fflush(stdout);
}
int main(int argc,char**argv){
 if(argc<4)return 1;
 D=atoi(argv[1]);int maxiter=atoi(argv[2]);rng.seed(atoi(argv[3]));
 if(D<15||D>MAXD||D%2!=1)return 1;
 vector<int> v;
 for(int i=0;i<D;i++){A[i][0]=(i+D-1)%D;A[i][1]=(i+1)%D;pin[i]=-1;}
 for(auto pr:vector<pair<int,int>>{{1,3},{4,0},{7,9},{10,12},{13,6}})
   pin[pr.first]=pr.second,pin[pr.second]=pr.first;
 for(int i=0;i<D;i++)if(pin[i]<0||pin[i]>i)v.push_back(i);
 shuffle(v.begin(),v.end(),rng);
 int j=0;
 for(int x:v){
  order[j++]=x;
  if(pin[x]>=0)order[j++]=pin[x];
 }
 setup();
 int changes=0;
 for(int iter=0;iter<maxiter;iter++){
   int i=rng()%D,k;
   for(k=0;k<D;k++,i=(i+1)%D)
     if(!pinned(i)&&cost(i))break;
   if(k==D){dump(iter);return 0;}
   int j=rng()%D;
   if(j==i||j==(i+1)%D||i==(j+1)%D||pinned(j))continue;
   if(i>j)swap(i,j);
   int old=cost(i)+cost(j,i);
   reverse(order+i+1,order+j+1);setup();
   int newc=cost(i)+cost(j,i);
   const double temp=argc>4?atof(argv[4]):0.0;
   bool accept=newc<=old||(temp>0&&(rng()/4294967296.0)<exp((old-newc)/temp));
   if(!accept){reverse(order+i+1,order+j+1);setup();}
   else changes+=newc-old;
 }
 int z=0,k=0;
 for(int i=0;i<D;i++)if(!pinned(i)&&cost(i)){z+=cost(i);k++;}
 printf("left %d %d, total change %d\n",z,k,changes);
}

