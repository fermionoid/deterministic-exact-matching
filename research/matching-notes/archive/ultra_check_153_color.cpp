// Color non-Y arcs, each contact consumes two different colors at each endpoint.
// Ensure every color used has total parity zero. At most t=20, h=2.
#include <algorithm>
#include <vector>
#include <iostream>
using namespace std;
int n,m,c,adj[2048][4],tag[2048],paint[2048],counts[2048],edge[2048][2],logbuf[2048],pos,calls,cap,acc;
void writearc(int i,int t){
    if(paint[i])abort();
    paint[i]=t;acc^=tag[i]*t;logbuf[pos++]=i;
    for(int v:edge[i])counts[v]++;
}
void restore(int k){
    while(pos>k){
        int i=logbuf[--pos];acc^=tag[i]*paint[i];paint[i]=0;
        for(int v:edge[i])--counts[v];
    }
}
bool put(int i,int t){
    int u=pos;
    if(paint[i])return paint[i]==t;
    writearc(i,t);
    while(u<pos){
        int i=logbuf[u++];
        for(int v:edge[i]){
            auto a=adj[v];int r=paint[a[0]],s=paint[a[1]],x=paint[a[2]],y=paint[a[3]];
            if((r&&r==s)||(x&&x==y))return false;
            int left=r|s,right=x|y;
            if(__builtin_popcount(left|right)>2)return false;
            if(left&&right){
                for(int j=0;j<4;j++)if(!paint[a[j]]&&paint[a[j^1]]&&(left|right)!=paint[a[j^1]]){
                    int T=(left|right)^paint[a[j^1]];
                    writearc(a[j],T);
                }
            }
        }
    }
    return true;
}
bool dfs(int k){
    if(++calls>cap)return false;
    if(pos==m)return !acc;
    int v=-1;
    for(int i=0;i<m/2;i++)if(counts[i]<4&&(v<0||counts[i]>counts[v])){v=i;if(counts[i]>=2)break;}
    auto a=adj[v];int h=-1;
    for(int j=0;j<4;j++)if(!paint[a[j]]&&(h<0||paint[a[j^1]])){h=j;if(paint[a[j^1]])break;}
    int p=pos;
    for(int t=1;t<(1<<min(c,k+1));t*=2){
        if(t==paint[a[h^1]])continue;
        if(put(a[h],t)&&dfs(k+(t==(1<<k))))return true;
        restore(p);
        if(calls>cap)return false;
    }
    return false;
}
int main(int argc,char**argv){
    c=atoi(argv[1]);cap=atoi(argv[2]);int cnt=0;
    while(cin>>m){
        if(m>2048)abort();
        fill(counts,counts+m,0);fill(paint,paint+m,0);
        for(int j=0;j<m;j++)cin>>tag[j];
        for(int j=0;j<m/2;j++)for(int l=0;l<4;l++){
            int x;cin>>x;adj[j][l]=x;edge[x][counts[x]++]=j;
        }
        for(int j=0;j<m;j++)if(counts[j]!=2)abort();
        fill(counts,counts+m,0);
        calls=pos=acc=0;
        if(dfs(0)){
            for(int j=0;j<m;j++)cout<<__builtin_ctz(paint[j]);
        }else cout<<(calls>cap?"cap":"no");
        cout<<'\n';
    }
}
