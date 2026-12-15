#include <vector>
#include <array>
#include <cstdio>
#include <random>
#include <cmath>
using namespace std;
mt19937 gen(771709);
int R(int n){return gen()%n;}
int main(){
  vector<int> incident[20];
  int u,v;
  for(int i=0;i<30;i++){
    if(scanf("%d%d",&u,&v)!=2)return 1;
    incident[u].push_back(i);incident[v].push_back(i);
  }
  int n;scanf("%d",&n);int A[100][30];
  vector<pair<int,int>> col[30];
  for(int i=0;i<n;i++)for(int j=0;j<30;j++){
    scanf("%d",&A[i][j]);if(A[i][j])col[j].push_back({i,A[i][j]});
  }
  for(int parity : {1,0}){
    int start[30];
    for(int i=0;i<30;i++)scanf("%d",start+i);
    int best=100000;int opt[30];
    for(int trial=0;trial<500;trial++){
      int x[30],b[100]={},r=0,g=10;
      auto move=[&](int i,int y){
        r+= (i<10?y:0)+max(0,-x[i]-y)-max(0,-x[i]);
        g+= (i<10?-y:0)+max(0,x[i]+y-1)-max(0,x[i]-1);
        for(auto [k,t]:col[i])b[k]+=t*y;
        x[i]+=y;
      };
      for(int i=0;i<30;i++){x[i]=0;move(i,start[i]);}
      auto violation=[&](){int bad=0;for(int j=0;j<n;j++)bad+=max(0,1-b[j]);return bad;};
      auto score=[&](){return 10*max(r,g)+min(r,g);};
      int bad=violation(),s=score();
      for(int k=0;k<35000;k++){
        double a=k/35000.;
        int idx[3],step[3],cnt;
        if(R(2)){
          cnt=1;idx[0]=R(30);step[0]=(R(2)?1:-1)*(parity+1);
        } else {
          cnt=3;int j=R(20);int sign=R(2)?1:-1;
          for(int i=0;i<3;i++){idx[i]=incident[j][i];step[i]=R(4)?sign:-sign;}
        }
        for(int i=0;i<cnt;i++)move(idx[i],step[i]);
        int b2=violation(),s2=score();
        double change=(b2-bad)*(6+a*30)+(s2-s);
        if(change<=0 || R(1000000)<1000000*exp(-change/(.25+(1-a)*20))) {
          bad=b2;s=s2;
          if(bad==0&&s<best){
            best=s;
            printf("parity=%d r=%d b=%d [",parity,r,g);
            for(int i=0;i<30;i++){opt[i]=x[i];printf("%d,",x[i]);}
            puts("]");fflush(stdout);
          }
        } else for(int i=0;i<cnt;i++)move(idx[i],-step[i]);
      }
      if(trial%10==1&&best<100000)for(int i=0;i<30;i++)start[i]=opt[i];
    }
  }
}
