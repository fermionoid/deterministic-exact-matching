// C++17. A is natural. Each bit is an A-legal set. Track the allowed parity
// of the next position in the second order, with both allowed before first use.
#include <array>
#include <algorithm>
#include <iostream>
#include <random>
#include <numeric>
#include <cmath>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint64_t;
using P=array<int,64>;
int n,k;
vector<U> cols[64];
int bits;
int best;
P win;
void build(int from,int need,U mask){
    if(!need){
        if(!(bits%64))for(int i=0;i<n;++i)cols[i].push_back(0);
        for(int i=0;i<n;++i)if(mask>>i&1)cols[i].back()|=U(1)<<(bits%64);
        ++bits;
        return;
    }
    for(int i=from;i<=n-need;i+=(mask?2:1))
        build(i+1,need-1,mask|(U(1)<<i));
}
void init(int N,int K){
    n=N;k=K;bits=0;
    for(auto& a:cols)a.clear();
    build(0,k,0);
    best=bits+1;
}
void show(int v,const P& p){
    cout<<n<<" "<<k<<" hits "<<v<<" order";
    for(int i=0;i<n;++i)cout<<" "<<p[i];
    cout<<endl;
}
int score(const P& p,int cap=1000000000){
    int sum=0;
    for(int j=0;j*64<bits;++j){
        U a=~U(0),b=a;
        for(int i=0;i<n;++i){
            U t=cols[p[i]][j];
            U next=b^((a^b)&t);
            b=a&~t;a=next;
            if(!(a|b))break;
        }
        U ok=a|b;
        if((j+1)*64>bits)ok&=(U(1)<<(bits%64))-1;
        sum+=__builtin_popcountll(ok);
        if(sum>=cap)break;
    }
    return sum;
}
long long leaves;
P p;
void traverse(int i,U available,int step){
    if(i==n){
        if(min(p[n-1],n-p[n-1])<step)return;
        ++leaves;
        int v=score(p,best);
        if(v<best){best=v;win=p;}
        return;
    }
    for(U s=available;s;s&=s-1){
        int z=__builtin_ctzll(s);
        int d=abs(p[i-1]-z);
        if(min(d,n-d)<step) continue;
        p[i]=z;
        traverse(i+1,available^(U(1)<<z),step);
    }
}
void exhaust(){
    // Rotate B to an edge of minimal cyclic A-distance and rotate/reflect A.
    leaves=0;
    for(int t=n/2;t>=1;--t){
        p[0]=0;p[1]=t;
        traverse(2,((U(1)<<n)-1)^1^(U(1)<<t),t);
    }
    cout<<"canonical leaves "<<leaves<<" ";
    show(best,win);
}
void heuristic(int rounds,int steps){
    mt19937_64 gen(123456789+k);
    for(int r=0;r<rounds;++r){
        iota(p.begin(),p.end(),0);
        if(r%3==0){
            int t;do{ t=1+gen()%(n/2); }while(gcd(t,n)!=1);
            for(int i=0;i<n;++i)p[i]=(i*t)%n;
        }else if(r%3==1)shuffle(p.begin(),p.begin()+n,gen);
        else p=win;
        int s=score(p);
        double start=max(1.,s*.05);
        for(int step=0;step<steps;++step){
            if(s<best){best=s;win=p;if(!s){show(best,win);return;}}
            int i=gen()%n,j=gen()%n;
            if(i==j)continue;
            if(i>j)swap(i,j);
            P q=p;
            switch(gen()%5){
                case 0:rotate(q.begin()+i,q.begin()+i+1,q.begin()+j+1);break;
                case 1:case 2:reverse(q.begin()+i,q.begin()+j+1);break;
                default:swap(q[i],q[j]);
            }
            double temp=start*pow(0.02/start,double(step)/steps);
            double R=generate_canonical<double,53>(gen);
            int lim=s+int(-temp*log(max(R,1.e-17)));
            int u=score(q,lim+1);
            if(u<=lim){s=u;p=q;}
        }
        if(s<best){best=s;win=p;}
    }
    show(best,win);
}
int main(int argc,char**argv){
    if(argc==1){
        for(int m:{5,7,9,11,13})
            for(int j=3;j<=min(5,m-2);j+=2){
                init(m,j);
                exhaust();
            }
    }else{
        init(atoi(argv[1]),atoi(argv[2]));
        if(argc==3)exhaust();else heuristic(atoi(argv[3]),atoi(argv[4]));
    }
    return 0;
}
