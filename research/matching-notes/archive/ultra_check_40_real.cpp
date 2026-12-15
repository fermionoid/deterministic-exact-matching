// Brute force on the original 2-component circle graph. All masks use small instances only.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
using mask=unsigned;
using Count=uint64_t;
constexpr int K=13;
int N,A,n,a,paired[2*K],chord[2*K],pos[K][2],Z[2*K],X[2*K];
mask L[K],good[1<<K],S[K],pool[1<<K];
int saved[1<<K];
Count totals[7],per[7],examples;
int pop(mask u){return __builtin_popcount(u);}
int low(mask u){return __builtin_ctz(u);}
bool connected(int shift){
    int u=0,k=0;
    do{
        bool prev=(u%2)^((shift>>(u>=A))&1);
        int first=u>=A?A:0,last=u>=A?N:A;
        u+=prev?-1:1;
        if(u<first)u=last-1;
        if(u>=last)u=first;
        u=paired[u];k++;
    }while(u);
    return k==n;
}
int word(int rot){
    int label[2*K],j=0;
    for(int w:{0,1}){
        int left=w?A:0,right=w?N:A;
        for(int i=left;i<right;i+=2){
            int u=i+((rot>>w)&1),v=u+1,b=u-1;
            if(v==right)v=left;
            if(b<left)b=right-1;
            X[u]=v;X[v]=u;Z[u]=b;Z[b]=u;
            label[u]=label[v]=j++;
        }
    }
    int index[K]={},u=0;
    for(int t=0;t<N;t++){
        int id=label[u];
        pos[id][index[id]++]=t;
        u=t%2?paired[u]:Z[u];
    }
    assert(!u);
    for(int i=0;i<n;i++){
        L[i]=0;
        for(int v=0;v<n;v++){
            auto inside=[&](int x){return pos[i][0]<x&&x<pos[i][1];};
            if(inside(pos[v][0])!=inside(pos[v][1]))L[i]|=1u<<v;
        }
        if(pop(L[i])&1)L[i]|=1u<<i;
    }
    int r=0;
    for(int i=0;i<A;i++)r+=paired[i]>=A;
    return r;
}
int rankOf(int beg,int end,mask C){
    mask rows[K];
    for(int i=beg;i<end;i++)rows[i]=L[i]&C;
    int p=beg;
    for(int j=0;j<n;j++){
        int i=p;
        while(i<end&&!(rows[i]>>j&1))i++;
        if(i==end)continue;
        swap(rows[i],rows[p]);
        for(int h=p+1;h<end;h++)if(rows[h]>>j&1)rows[h]^=rows[p];
        p++;
    }
    return p-beg;
}
// The kernel is represented by ALL its nonzero members, grouped by the unique d
// on their support. Enumerate the arbitrary outside bits as well.
int alternative(){
    mask all=(1u<<n)-1;
    fill(pool,pool+(1<<n),0);
    for(mask x=1;x<=all;x++){
        mask y=0;
        for(mask s=x;s;s&=s-1)y^=L[low(s)];
        if(y&~x)continue;
        mask complement=all^x;
        for(mask t=complement;;t=(t-1)&complement){
            mask d=t|y;
            pool[d]|=x;
            if(d&&pool[d]==all)return d;
            if(!t)break;
        }
    }
    return 0;
}
bool alt(mask P){
    if(!P)return true;
    int first=low(P)&1,r=first;
    for(;P;P&=P-1){
        if((low(P)&1)!=r)return false;
        r^=1;
    }
    return r==first;
}
int solve(mask R){
    if(!R)return 0;
    if(saved[R])return saved[R];
    int m=n+1;
    for(mask t=R;t;t=(t-1)&R)if(t&R&-R&&good[t])m=min(m,1+solve(R^t));
    return saved[R]=m;
}
int minimumGroups(){
    mask all=(1u<<n)-1,part=(1u<<A)-1;
    for(mask t=1;t<=all;t++){
        saved[t]=0;
        mask m=0;
        for(mask u=t;u;u&=u-1)m|=S[low(u)];
        good[t]=t!=all&&alt(m&part)&&alt(m&~part);
    }
    return solve(all);
}
bool tree(int lo,int hi){
    mask U=((1u<<hi)-1)^((1u<<lo)-1);
    int e=0;
    for(int i=lo;i<hi;i++)e+=pop(L[i]&U&~(1u<<i));
    if(e!=2*(hi-lo-1))return false;
    mask r=1u<<lo;
    for(int i=lo;i<hi;i++)for(mask c=r;c;c&=c-1)r|=L[low(c)]&U;
    return r==U;
}
void check(){
    for(int i=0;i<4;i++)if(!connected(i))return;
    totals[0]++;
    int t=minimumGroups(),flags=0,rank=-1;
    for(int rot=0;rot<4;rot++){
        int r=word(rot);
        assert(rankOf(0,n,~0u)==n-2);
        rank=rankOf(0,a,~((1u<<a)-1));
        assert(rank*2+2==r);
        for(int i=0;i<n;i++)assert(!(pop(L[i])&1)&&!(pop(L[i]>>a)&1));
        int d=alternative();
        flags|=(!!d)<<rot;
        if(d&&t>n){cerr<<"bad implication\n";abort();}
        if(!d&&(!tree(0,a)||!tree(a,n)))totals[5]++;
        if(!d&&t<=n&&examples++<3){
            cout<<"reverse fails "<<n<<' '<<a<<" rot "<<rot<<" rank "<<rank<<" groups "<<t<<" M ";
            for(int i=0;i<n;i++)cout<<low(S[i])<<'-'<<low(S[i]&(S[i]-1))<<' ';
            cout<<" L ";for(int i=0;i<n;i++)cout<<L[i]<<' ';cout<<endl;
        }
    }
    if(flags&1)totals[1]++;
    else if(t<=n)totals[2]++;
    else totals[3]++;
    if(flags&&flags!=15)totals[4]++;
    if(t>n&&rank>1)totals[6]++;
}
void gen(mask U,int k){
    if(!U){check();return;}
    int i=low(U);
    mask W=U^(1u<<i);
    for(mask c=W;c;c&=c-1){
        int j=low(c);
        paired[i]=j;paired[j]=i;
        S[k]=(1u<<i)|(1u<<j);
        gen(W^(1u<<j),k+1);
    }
}
int main(int argc,char**argv){
    if(argc!=3)return 1;
    for(n=atoi(argv[1]);n<=atoi(argv[2]);n++){
        assert(n>=2&&n<=K);N=2*n;
        fill(totals,totals+7,0);
        for(a=1;a<=n/2;a++){
            A=2*a;gen((1u<<N)-1,0);
        }
        cout<<N;for(auto x:totals)cout<<' '<<x;cout<<endl;
    }
}
