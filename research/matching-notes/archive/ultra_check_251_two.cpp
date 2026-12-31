// Removing the all-minus circle's first and last uses isolates a
// single growing interval in the other circle. Search the relaxation.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
bool blocked(string w) {
    int n=w.size(), D=2*count(w.begin(),w.end(),'+')-n;
    if(D<3)return false;
    w+=w;
    int a[1200],u[600]={},v[600]={},b[600]={};a[0]=0;assert(n<599);
    for(int i=0;i<2*n;i++)a[i+1]=a[i]+(w[i]=='+'?1:-1);
    for(int l=1;l<n;l++){
        u[n]=u[0];v[n]=v[0];v[n+1]=v[1];
        for(int i=0;i<n;i++){
            int z=a[i+l]-a[i];
            b[i]=(z==1) || ((u[i]&&w[i+l-1]=='+')||(u[i+1]&&w[i]=='+'))
            ||(l>=3&& ((v[i]&&w[i+l-1]!=w[i+l-2])||(v[i+1]&&w[i]!=w[i+l-1])||(v[i+2]&&w[i]!=w[i+1])));
            if(b[i]&&z==D-1)return false;
        }
        for(int i=0;i<n;i++){v[i]=u[i];u[i]=b[i];}
    }
    return true;
}
int score(const string& w){return count(w.begin(),w.end(),'+')*2;}
int main(int argc,char**argv){
    int total=argc>1?atoi(argv[1]):1000;
    mt19937 gen(251); string seed;
    for(int i=0;i<7;i++)seed+=string(10,'+')+string(12,'-')+string(10,'+')+string(3,'-');
    assert(blocked(seed));string best=seed,cur=seed;
    for(int it=0;it<total;it++){
        if(it%1200==0)cur=best;
        string w=cur;
        int n=1+gen()%6;
        for(int j=0;j<n;j++){
            int i=gen()%w.size();
            switch(gen()%6){
            case 0:case 1:w.insert(i,1,w[i]);break;
            case 2:w[i]=w[i]=='+'?'-':'+';break;
            default:w.erase(i,1);break;
            }
        }
        if(score(w)>score(best)+8||w.size()>best.size()+9)continue;
        if(!blocked(w))continue;
        if(score(w)>score(cur)&&gen()%5)continue;
        cur=w;
        if(make_pair(score(cur),cur.size())<make_pair(score(best),best.size())){
            best=w;
            cout<<it<<" "<<score(w)<<" "<<score(w)-int(w.size())<<" "<<w<<endl;
        }
    }
    cout<<"best "<<score(best)<<" "<<score(best)-int(best.size())<<" "<<best<<endl;
}
