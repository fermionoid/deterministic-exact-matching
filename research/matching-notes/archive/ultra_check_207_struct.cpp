// Round 207. Deterministic pseudorandom search for sparse three-cycle layers.
// Directly swap successors at physical positions, no compression. 
#include <iostream>
#include <vector>
#include <numeric>
#include <random>
#include <algorithm>
#include <array>
#include <set>
#include <cstdint>
using namespace std;
using V=vector<int>;
static mt19937_64 rng(2071729);
V identity(int m){V p(m);iota(p.begin(),p.end(),0);return p;}
bool cycle(const V&p,int d){
    int m=p.size(),i=0,t=0;
    do{i=(p[i]+d)%m;++t;}while(i);
    return t==m;
}
bool p1f(const V&p){
    int m=p.size();V z=p;
    sort(z.begin(),z.end());
    if(z!=identity(m))abort();
    return cycle(p,0)&&cycle(p,1);
}
void printp(const V&p){for(int v:p)cout<<v<<' ';}
uint64_t tests=0,layer=0,trials=0;
int slow=0,miss=0;
V order,perm,sel,seen;
bool witness(const V&p,int k){
    int m=p.size(),n=2*m;
    for(int i=0;i<n;i++){perm[i]=i+1;sel[i]=0;seen[i]=0;}
    perm[n-1]=0;
    for(int t=0;t<k;t++){
        int i=order[t],a=2*i,b=2*p[i]+1;
        sel[a]=1;sel[b]=-1;swap(perm[a],perm[b]);
    }
    int c=0;
    for(int a=0;a<n;a++)if(!seen[a]){
        if(++c>3)return false;
        int d=0,i=a;
        do{seen[i]=1;d+=sel[i];i=perm[i];}while(i!=a);
        if(!d)return false;
    }
    return c==3;
}
bool exact(const V&p,int k,int start,int take){
    if(!take)return witness(p,k);
    int m=p.size();
    for(int i=start;i<=m-take;i++){
        order[k-take]=i;
        if(exact(p,k,i+1,take-1))return true;
    }
    return false;
}
bool verify(const V&p,bool all=true){
    int m=p.size();
    if(!p1f(p))return false;
    bool diam=true;
    for(int i=0;i<m;i++)if((p[i]-i+m)%m!=(m-1)/2)diam=false;
    if(diam)return false;
    V defects,back;
    for(int i=0;i<m;i++)((p[i]-i+m)%m==(m-1)/2?back:defects).push_back(i);
    ++tests;order=identity(m);perm.resize(2*m);sel.resize(2*m);seen.resize(2*m);
    for(int k=2;k<=m-3;k+=2) {
        if(!all && k>6 && k<m-7 && k%10!=0 && k!=2*(m/4))continue;
        ++layer;
        int t;
        const int budget=2000;
        for(t=1;t<=budget;t++){
            if(t<=2){
                iota(order.begin(),order.end(),0);
                if(t==2)swap(order[k-1],order[k]);
            } else if(t<=80 && defects.size()<=8){
                int t0=min(k,(int)defects.size()),t1=max(0,k-(int)back.size());
                int a=t1+(t-3)%(t0-t1+1);
                shuffle(defects.begin(),defects.end(),rng);shuffle(back.begin(),back.end(),rng);
                auto u=copy(defects.begin(),defects.begin()+a,order.begin());
                u=copy(back.begin(),back.end(),u);copy(defects.begin()+a,defects.end(),u);
            } else if(t<60 || t%3==1){
                int start=rng()%m,x=1+rng()%(k-1),y=rng()%(m-k+1);
                for(int j=0;j<m;j++)order[j]=(start+j+(j<x?0:(j<k?y:(j<k+y?x-k:0))))%m;
            }else shuffle(order.begin(),order.end(),rng);
            ++trials;
            if(witness(p,k))break;
        }
        slow=max(t,slow);
        if(t>budget){
            if(m<=25 || (k==2 && m<=121) || (k==m-3 && m<=81)) {
                if(!exact(p,k,0,k)){
                    cout<<"COUNTER "<<m<<" "<<k<<" ";printp(p);cout<<endl;exit(0);}
                order=identity(m);
            } else {
                ++miss;
                if(miss<=3){cout<<"unresolved m="<<m<<" k="<<k<<" p[0]="<<p[0]<<endl;}
            }
        }
    }
    return true;
}
V fromBeta(const V&beta){
    int m=beta.size();V p(m);
    for(int i=0;i<m;i++)p[i]=((beta[2*i%m]+(beta[2*i%m]%2?0:m))-1)/2;
    return p;
}
// natural A=+1, B on labels in order b; need AB^-1 one cycle.
V fromB(const V&b){
    int m=b.size();V B(m),step(m),coord(m),p(m);
    for(int i=0;i<m;i++){
        int a=b[i],c=b[(i+1)%m];B[a]=c;step[c]=(a+1)%m;
    }
    if(!cycle(step,0))return {};
    for(int i=0,j=0;i<m;i++,j=step[j])coord[j]=i;
    for(int i=0;i<m;i++)p[coord[i]]=coord[B[i]];
    if(!p1f(p))abort();
    return p;
}
void summary(string name,int m){
    cout<<name<<" through "<<m<<" tests="<<tests<<" layer="<<layer<<" trials="<<trials<<" slow="<<slow<<" missed="<<miss<<endl;
    tests=layer=trials=slow=miss=0;
}
int main(int argc,char**argv) {
    int mode=argc>1?atoi(argv[1]):0;
    if(mode==0||mode==1){
        for(int m=5;m<=101;m+=2)for(int d=1;d<m-1;d++){
            V p=identity(m);for(int&i:p)i=(i+d)%m;verify(p);
        }
        summary("all shifts",101);
        for(int m=5;m<=41;m+=2)for(int i=1;i<m-2;i++)for(int j=i+1;j<m-1;j++)for(int k=j+1;k<m;k++){
            V b=identity(m);
            swap(b[0],b[j]); swap(b[i],b[k]);
            if(!verify(fromBeta(b)))abort();
        }
        summary("halfturn two exchanges",41);
    }
    if(mode==0||mode==2){
        for(int m=7;m<=61;m+=2)for(int i=1;i<m-1;i++)for(int j=i+1;j<m;j++){
            V b=identity(m);reverse(b.begin(),b.end());swap(b[0],b[i]);swap(b[i],b[j]);
            for(int t=0;t<2;t++){
                auto p=fromB(b);if(!p.empty())verify(p);
                swap(b[i],b[j]);
            }
        }
        summary("reverse tour perturbations",61);
        for(int m=7;m<=61;m+=2)for(int rep=0;rep<500;rep++){
            V b=identity(m);
            int part=4+2*(rng()%(min(11,m-2)/2-1));
            V a=identity(m);shuffle(a.begin(),a.end(),rng);
            for(int i=0;i<part;i+=2)swap(b[a[i]],b[a[i+1]]);
            verify(fromBeta(b));
        }
        summary("random halfturn exchanges",61);
    }
    if(mode==0||mode==4){
        for(int r=1;r<=101;r+=2) {
            int m=5*r;V p(m);int q[]={1,3,5,4,2};
            for(int i=0;i<m;i++)p[i]=(5*(i/5)+q[i%5])%m;
            if(!verify(p))abort();
        }
        summary("nested",505);
    }
    if(mode==0||mode==3){
        // p periodic with p(i+h) = p(i)+h, arbitrary shifts of fibres.
        for(int h:{3,5,7,9,11})for(int r:{3,5,7,9,11}) {
            int m=h*r;
            for(int rep=0;rep<100;rep++) {
                V q=identity(h);
                do{shuffle(q.begin(),q.end(),rng);}while(!p1f(q));
                V p(m),a(h);
                do{
                    for(int&x:a)x=rng()%r;
                    for(int i=0;i<m;i++)p[i]=q[i%h]+h*((i/h+a[i%h])%r);
                }while(!p1f(p));
                verify(p);
            }
        }
        summary("periodic",121);
        for(int m:{51,101,151,201,251,301,401,501,1001}){
            for(int c:{1,2,(m-1)/2-1,m/3}) {
                V p=identity(m);for(int&i:p)i=(i+c)%m;
                verify(p);
            }
            for(int q=0;q<6;q++) {
                int i=1,j=2,k=3;
                if(q==1){i=1;j=m-2;k=m-1;}
                if(q==2){i=m/4;j=m/2;k=m-1;}
                if(q==3){i=m-4;j=m-3;k=m-2;}
                if(q==4){i=2;j=3;k=5;}
                if(q==5){i=1;j=m/2;k=m/2+1;}
                V b=identity(m);swap(b[0],b[j]);swap(b[i],b[k]);verify(fromBeta(b));
            }
            summary("large families",m);
        }
    }
}
