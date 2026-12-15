#include <algorithm>
#include <iostream>
#include <vector>
#include <numeric>
#include <random>
using namespace std;
int M,d,best;
vector<int> q;
bool check(){
    // odd bounded relation
    int sum=accumulate(q.begin(),q.end(),0),target=M*sum/2;
    vector<bool> can(target+1);can[0]=1;
    for(int v:q)for(int y=0;y<M;y++)for(int j=target;j>=v;--j)if(can[j-v])can[j]=1;
    if(can[target])return false;
    int k[32],rr[32];
    for(int h:q)for(int t=1;t<=h/2;t++){
        int norm=0;
        for(int j=0;j<d;j++){
            int a=q[j]*t;
            k[j]=(a+h/2)/h;
            rr[j]=h*k[j]-a;
            norm+=abs(rr[j]);
        }
        if((M-2)*norm>=h)continue;
        for(int alt=-1;alt<(M==3?d:0);alt++){
            if(alt!=-1 && norm+ h-2*abs(rr[alt])>=h) continue;
            int K=0,neg=0,pos=0,nrm=0;
            for(int j=0;j<d;j++){
                int a=k[j]+(alt==j?(rr[j]>0?-1:1):0);
                K+=a;
                int x=a*h-q[j]*t;
                if(a>0)neg=max(neg,-x);
                if(a<q[j])pos=max(pos,x);
                nrm+=abs(x);
            }
            if(K%2 && M*nrm-2*(pos+neg)<h)return false;
        }
    }
    return true;
}
void attempt(){
    int n=M*accumulate(q.begin(),q.end(),0);
    if(n>=best || n%2)return;
    if(check()){
        best=n;
        cout<<"M "<<M<<" n "<<n<<" q";for(int i:q)cout<<" "<<i;cout<<endl;
    }
}
void dfs(int left,int x,int quota){
    if(!left){attempt();return;}
    for(int i=x;i*left<=quota && M*(accumulate(q.begin(),q.end(),0)+i*left)<best;i++){
        q.push_back(i);dfs(left-1,i,quota-i);q.pop_back();
    }
}
int main(int argc,char**argv){
    M=atoi(argv[1]);d=atoi(argv[2]);best=atoi(argv[3])+1;
    if(argc==4){dfs(d,2,best/M);return 0;}
    mt19937 rnd(257);
    for(int i=0;i<atoi(argv[4]);i++){
        q.clear();int b=max(2,int((best-1)/M*1.8/d));
        for(int j=0;j<d;j++)q.push_back(2+rnd()%(b-1));
        sort(q.begin(),q.end());
        attempt();
    }
}
