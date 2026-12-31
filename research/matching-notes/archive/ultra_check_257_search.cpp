// Search q for a modular obstruction with a dual Lee-norm bound.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using ll=long long;
int M,d;
mt19937 rng(257);
vector<int> q;
bool check(int P){
    // No short multiple. Composite moduli allowed.
    int r[32]={};
    for(int a=1;a<=P/2;a++){
        int cost=0;
        for(int j=0;j<d;j++){
            r[j]+=q[j]; if(r[j]>=P)r[j]-=P;
            cost+=min(r[j],P-r[j]);
        }
        if(cost*(M-2)<P)return false;
    }
    // No bounded odd combination vanishes modulo P.
    vector<int> sums{0};
    for(int j=0;j<d;j++){
        vector<int> more;
        for(int s:sums)for(int c=-M;c<=M;c+=2)more.push_back((s+P*M+q[j]*c)%P);
        sort(more.begin(),more.end());more.erase(unique(more.begin(),more.end()),more.end());
        if((int)more.size()==P)return false;
        sums.swap(more);
    }
    return !binary_search(sums.begin(),sums.end(),0);
}
int main(int argc,char**argv){
    M=atoi(argv[1]);d=atoi(argv[2]);
    int lo=atoi(argv[3]),hi=atoi(argv[4]),times=atoi(argv[5]);
    ll best=1LL<<62;
    for(int it=0;it<times;it++){
        int P=(lo+rng()%(hi-lo+1))|1;
        if(P*M>=best)continue;
        q.resize(d);
        for(int& x:q)x=2+rng()%(P/2-1);
        sort(q.begin(),q.end());
        int sum=accumulate(q.begin(),q.end(),0);
        int cnt=(sum+P-1)/P;
        if((cnt+sum)%2)cnt++;
        ll n=(sum+cnt*P)*M;
        if(n<best && check(P)){
            best=n;
            cout<<"M "<<M<<" d "<<d<<" n "<<n<<" P "<<P<<" count "<<cnt<<" q";
            for(int v:q)cout<<" "<<v;
            cout<<" iter "<<it<<endl;
            hi=min(hi,int(best/M));
            if(hi<lo)break;
        }
    }
}
