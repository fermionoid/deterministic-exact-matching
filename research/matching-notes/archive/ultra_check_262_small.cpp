// Every possible 5-by-4 bipartite instance, parallel colors allowed.
// Choose the two putative target holes as the last two rows.
// Any permutation of the first three rows or of the columns is immaterial.
#include <iostream>
#include <array>
#include <algorithm>
#include <cstdint>
using namespace std;
int E[256][4]; // row to edge-color mask
int Z[256][256][4][4]; // possible two-row totals on column pair

int fold(int mask,int c){return ((c&1)?mask:0)|((c&2)?mask<<1:0);}
int three(int a,int b,int c,int missing){
    int s=0;
    for(int i=0;i<4;i++)if(i!=missing)
       s |= fold(Z[a][b][i][missing],E[c][i]);
    return s;
}
int four(int a,int b,int c,int d){
    int s=0;
    for(int j=0;j<4;j++)s|=fold(three(a,b,c,j),E[d][j]);
    return s;
}
int main(){
    for(int x=0;x<256;x++)for(int j=0;j<4;j++)E[x][j]=(x>>(2*j))&3;
    for(int x=0;x<256;x++)for(int y=0;y<256;y++)
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j){
            int a=0,b=3;
            while(a==i||a==j)a++;
            while(b==i||b==j)b--;
            Z[x][y][i][j]=fold(E[x][a],E[y][b])|fold(E[x][b],E[y][a]);
        }
    uint64_t pairs=0,good=0,covered=0;
    // First row sorted by a common permutation of the columns, rows 2 and 3 unordered.
    for(int a=1;a<256;a++){
      if(!is_sorted(E[a],E[a]+4))continue;
      for(int b=1;b<256;b++)for(int c=b;c<256;c++){
        int possible[256],w=0,s[4];
        for(int i=0;i<4;i++)s[i]=three(a,b,c,i);
        for(int d=1;d<256;d++){
            int z=0;
            for(int i=0;i<4;i++)z|=fold(s[i],E[d][i]);
            if(z==31)possible[w++]=d;
        }
        for(int u=0;u<w;u++){
            pairs++;
            int d=possible[u],e=0;
            // For the final row use all edges that cannot cause another hole of cost 2.
            // Supersets preserve both the five required counts and exposability.
            for(int i=0;i<4;i++){
              int z=three(a,b,d,i)|three(a,c,d,i)|three(b,c,d,i);
              if(!(z&4))e|=1<<(2*i);
              if(!(z&2))e|=2<<(2*i);
            }
            if(four(a,b,c,e)!=31)continue;
            int x=four(a,b,d,e);
            if(x&4)continue;
            int y=four(a,c,d,e);
            if(y&4)continue;
            int z=four(b,c,d,e);
            if(z&4)continue;
            good++;
            // In a bipartite instance all left vertices must be exposable.
            if(!x||!y||!z)continue;
            if(covered++==0)cout<<"first "<<a<<" "<<b<<" "<<c<<" "<<d<<" "<<e<<endl;
        }
      }
    }
    cout<<"first choices "<<pairs<<" no extra t "<<good<<" all left exposable "<<covered<<endl;
}
