#include <algorithm>
#include <iostream>
#include <cstring>
#include <string>
#include <vector>
#include <random>
using namespace std;
const int N=29;
struct PM {unsigned p,q; int sign;};
int n,F,Q[N],R[N],cols[N],shift0;
long long examined,nonzero,neg,zero,dead;
long long low=1LL<<50;
int lowQ[N],lowpm,lowd;
int nprint=3;
vector<PM> bins[N];
inline int bit(int i){return 1<<i;}
inline int pc(unsigned s){return __builtin_popcount(s);}
inline int id(unsigned s){return __builtin_ctz(s);}
void enumPM(int rows,int used,unsigned p,unsigned q,int inv){
    if(rows==0){
        bins[pc(p|q)].push_back({p,q,inv&1?-1:1});
        return;
    }
    int h=0,mn=4;
    for(int s=rows;s;s&=s-1){
        int k=id(s),z=pc(cols[k]&~used);
        if(z<mn){if(!z)return;h=k;mn=z;if(z==1)break;}
    }
    int v=bit(h);
    int r=inv^pc((v-1)&~rows);
    for(int s=cols[h]&~used;s;s&=s-1){
        int y=s&-s;
        enumPM(rows^v,used|y,p|(y==bit((h+1)%n)?v:0),q|(y==bit(Q[h])?v:0),r^pc((y-1)&used));
    }
}
void show(long long score,int d,const PM& pm,const char* label){
    cout<<label<<" m "<<n<<" value "<<score<<" d "<<d<<" count "<<bins[d].size()<<" Q";
    for(int i=0;i<n;i++)cout<<" "<<Q[i];
    cout<<" S ";
    for(int i=0;i<n;i++)cout<<((pm.p>>i&1)?'P':(pm.q>>i&1)?'Q':'I');
    cout<<endl;
}
void inspect(){
    for(int d=0;d<=n;d++)bins[d].clear();
    for(int i=0;i<n;i++)cols[i]=bit(i)|bit((i+1)%n)|bit(Q[i]);
    enumPM(F,0,0,0,0); examined++;
    for(int d=1;d<=n;d++)if(!bins[d].empty()){
        auto &L=bins[d];
        long long total=0;
        for(auto x:L){
            long long score=0;
            for(auto y:L){
                int dist=pc((x.p^y.p)|(x.q^y.q));
                score+= (dist&1?-1:1)*x.sign*y.sign*(1LL<<(n-dist));
            }
            total+=score;
            if(score==0){if(++zero<=nprint)show(score,d,x,"ZERO");}
            else if(score<0){if(++neg<=nprint)show(score,d,x,"NEG");}
            else nonzero++;
            if(score<low){low=score;if(score<=0)show(score,d,x,"LOW");}
        }
        if(!total){dead++;show(0,d,L[0],"DEAD");}
    }
}
bool loop(const int *q,int j,int end){while(j<end) j=q[j];return j==end;}
void visit(int i,int unused){
    if(i==n){
        for(int t=1;t<n;t++)if((Q[t]-t+n)%n==shift0){
            int j=1;
            while(j<n&&(Q[(t+j)%n]-t+n)%n==Q[j])j++;
            if(j<n && (Q[(t+j)%n]-t+n)%n<Q[j])return;
            if(j==n)break;
        }
        inspect();
        return;
    }
    for(int s=unused;s;s&=s-1){
        int j=id(s),k=(j+n-1)%n;
        if((j-i+n)%n<shift0)continue;
        if(i+1<n&&(loop(Q,j,i)||loop(R,k,i)))continue;
        Q[i]=j;R[i]=k;
        visit(i+1,unused^bit(j));
    }
}
bool single(const int* q){
    int j=0;
    for(int i=1;i<n;i++){j=q[j];if(!j)return false;}
    return true;
}
int main(int ac,char**av){
    if(ac<2)return 2;
    n=atoi(av[1]);
    if(n<3||n>=N||n%2==0)return 3;
    F=bit(n)-1;
    if(ac>2 && string(av[2])=="near"){
        if(n!=15)return 2;
        int roots[][15]={{6,0,1,2,3,7,8,9,10,11,12,13,14,4,5},
                         {4,0,1,5,6,7,8,9,10,11,12,13,14,2,3},
                         {5,4,1,0,6,7,8,9,10,11,12,13,14,2,3}};
        for(auto &root:roots){
            for(int mask=0;mask<=F;mask++){
                if(pc(mask)!=5)continue;
                vector<int> ix,im;
                for(int i=0;i<n;i++){
                    if(mask&bit(i)){ix.push_back(i);im.push_back(root[i]);}
                    Q[i]=root[i];
                }
                sort(im.begin(),im.end());
                do{
                    for(int i=0;i<5;i++)Q[ix[i]]=im[i];
                    if(!single(Q))continue;
                    for(int i=0;i<n;i++)R[i]=(Q[i]+n-1)%n;
                    if(single(R))inspect();
                }while(next_permutation(im.begin(),im.end()));
            }
        }
    }
    else if(ac==2){
        for(shift0=2;shift0<n;shift0++){
            Q[0]=shift0;R[0]=shift0-1;
            visit(1,F^bit(shift0));
        }
    }else{
        mt19937 gen(230+n);
        int repeat=atoi(av[2]), pi[N];
        for(int i=0;i<n;i++)pi[i]=i;
        while(examined<repeat){
            shuffle(pi+1,pi+n,gen);
            for(int i=0;i<n;i++)Q[pi[i]]=pi[(i+1)%n];
            for(int i=0;i<n;i++)R[i]=(Q[i]+n-1)%n;
            if(single(R))inspect();
        }
    }
    cerr<<"m "<<n<<" graphs "<<examined<<" pos "<<nonzero<<" zero "<<zero<<" neg "<<neg<<" allzero "<<dead<<" min "<<low<<endl;
}
