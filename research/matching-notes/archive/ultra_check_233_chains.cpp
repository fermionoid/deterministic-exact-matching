// Exact necessary conditions for all-active simple words missing two chords.
// Generate maximal consecutive runs by their opening and closing blocks.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
const int MAX=80;
int m, birth[MAX], len[MAX], sgn[MAX], last[MAX], mate[MAX*2];
int lim[2*MAX][2*MAX+1];
long long nodes, nend, both, full;
long long tri(long long x){return x*(x-1);}
long long poly(int a,int d,int x){ // sum_{p=a..a+d-2} (x-p)(x-p-1)
    long long t=x-a;
    return (d-1)*t*(t-1)-(d-1)*(d-2)*t+(d-1)*(d-2)*d/3;
}
int sumP(int a,int d){return (d-1)*(2*a+d-2)/2;}
int sumQ(int a,int d){return (d-1)*a*(a+d-2)+(d-1)*(d-2)*(2*d-3)/6;}
bool atClose(int o,int i){
    int a=birth[i],d=len[i],s=sgn[i];
    for(int h=0;h<d;h++){
        int x=a+h;
        long long one=0,two=0;
        for(int j=0;j<o;j++){
            if(j==i)continue;
            int c=(birth[j]>a)+(last[j]>=0 && last[j]>a);
            if(c==0)continue;
            long long z=sgn[j]*poly(birth[j],len[j],x);
            (c==1?one:two)+=z;
        }
        if(s<0)one-=poly(a,d,x);
        else two+=poly(x,d-h,x);
        if(one||two)return false;
    }
    return true;
}
void finish(int o){
    // Global signatures and the two linear-coefficient constraints, including all overlaps
    ++nend;
    long long H[MAX*2]={}, L[MAX*2]={}, R[MAX*2]={},n=0;
    for(int i=0;i<o;i++){
        int a=birth[i], b=last[i],d=len[i],s=sgn[i];
        for(int h=0;h<d;h++){
            int x=a+h,y=b+(s>0?d-1-h:h);
            mate[x]=y;mate[y]=x;
            for(int j=x;j<y;j++){H[j]++;L[j]+=x;R[j]+=y;}
        }
    }
    for(int a=0;a<2*m-1;a++)if(mate[a]>a && mate[a+1]>a+1 && abs(mate[a]-mate[a+1])==1)n++;
    if(n!=m-o)return; // unmerged runs
    long long lin=0,con=0,left=0,right=0;
    for(int i=0;i<o;i++){
        int a=birth[i],b=last[i],d=len[i],s=sgn[i];
        for(int j=0;j<d-1;j++){
            int p=a+j,r=b+(s>0?d-2-j:j);
            lin+=s*(H[p]+H[r]);con+=s*H[p]*H[r];
            left+=s*(L[p]+L[r]-(2*p+1)*(H[p]+H[r]));
            right+=s*(R[p]+R[r]-(2*r+1)*(H[p]+H[r]));
        }
    }
    if(lin||con||left||right)return;
    ++both;
    for(int a=0;a<2*m;a++)if(mate[a]>a){
        int b=mate[a];
        long long one=0,two=0;
        for(int j=0;j<o;j++)
        for(int h=0;h<len[j]-1;h++){
            int p=birth[j]+h,r=last[j]+(sgn[j]>0?len[j]-2-h:h);
            int c=(p>=a&&p<b)+(r>=a&&r<b);
            if(c)(c==1?one:two)+=sgn[j]*tri(b-r);
        }
        if(one||two)return;
    }
    ++full;
    cout<<"candidate "<<m;
    for(int a=0;a<2*m;a++)if(mate[a]>a)cout<<" "<<a<<","<<mate[a];
    cout<<endl;
}
void rec(int x,int o,int op,int rem,int balance,int p,int q,int r,int v){
    ++nodes;
    if(!rem && (balance||p||q))return;
    if(x==2*m){if(!r&&!v)finish(o);return;}
    if(rem>=2){
        int plus=lim[rem][MAX+balance], minus=plus+balance;
        if(plus<0)return;
        // From now on all first cuts lie in [x,2m-2]. Bound first, second
        // and reflected second moments by the separate counts of either sign.
        int w=2*m-2-x;
        int u=balance*x-p,v=-q+2*x*p-balance*x*x,y=-balance*w*w-2*w*u+v;
        if(u>plus*w||u< -minus*w||v>plus*w*w||v< -minus*w*w||
           y>plus*w*w||y< -minus*w*w)return;
        if(rem<4 && (balance==0||u%(-balance)!=0 && rem==2))return;
        for(int d=2;d<=rem;d++)if(rem-d!=1){
            for(int s=-1;s<=1;s+=2){
                if(s>0&&d>3)continue;
                birth[o]=x;len[o]=d;sgn[o]=s;last[o]=-1;
                rec(x+d,o+1,op+1,rem-d,balance+s*(d-1),p+s*sumP(x,d),q+s*sumQ(x,d),r,v);
            }
        }
    }
    if(!op)return;
    for(int i=0;i<o;i++)if(last[i]<0){
        int s=sgn[i],d=len[i];
        if(s>0 && x==birth[i]+d)continue;
        if(!atClose(o,i))continue;
        last[i]=x;
        rec(x+d,o,op-1,rem,balance,p,q,r+s*sumP(x,d),v+s*sumQ(x,d));
        last[i]=-1;
    }
}
int main(int argc,char** argv){
    if(argc!=2)return 1;
    m=atoi(argv[1]);if(m<2||m>=MAX)return 1;
    for(int r=0;r<=m;r++)for(int b=-m;b<=m;b++){
        int p=-1;
        for(int i=0;i<=r;i++){
            int j=i+b;
            if(j>=0&&(3*i+1)/2+j+(j>0)<=r)p=i;
        }
        lim[r][MAX+b]=p;
    }
    rec(0,0,0,m,0,0,0,0,0);
    cerr<<"m="<<m<<" nodes="<<nodes<<" after moments="<<nend<<" after infinity checks="<<both<<" final="<<full<<"\n";
}
