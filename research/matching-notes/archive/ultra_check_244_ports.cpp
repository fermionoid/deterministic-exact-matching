// Terminal of degree 1 after deleting its outer M edge. Search for large families
// on a fixed internally admissible H. Label sets are exact 3-bit masks.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using U=unsigned;
U bit(int i){return 1u<<i;}
U roll(U x,int j){return ((x<<j)|(x>>(3-j)))&7;}
int n;
struct Edge{int a,b,c;};
vector<Edge> E;
struct Port{int a,b,x,y;U mask;};
vector<Port> q;
vector<pair<int,int>> v[20];
signed char pm[1<<18];
U f(U mask){
    if(pm[mask]>=0)return pm[mask];
    int u=__builtin_ctz(mask);U t=0;
    for(auto [i,w]:v[u])if(mask&bit(i))t|=roll(f(mask^bit(i)^bit(u)),w);
    return pm[mask]=t;
}
U pmrem(U d){return f((bit(n)-1)^d);}
bool good(int i,int j){
    auto a=q[i],b=q[j];
#ifdef STRICT
    return a.a==b.b||!pmrem(bit(a.a)|bit(b.b));
#else
    return a.a==b.b||!(roll(pmrem(bit(a.a)|bit(b.b)),(a.x+b.y)%3)&6);
#endif
}
bool ok(int i,int j){
    auto a=q[i],b=q[j];
    return (a.mask&b.mask)||!(roll(pmrem(a.mask|b.mask),(a.x+a.y+b.x+b.y)%3)&4);
}
using Sub=pair<U,int>;
bool before[1024][1024];
int lim,record=0,visits,cap;
long long allvis;
bool show;
vector<int> chosen;
void run(vector<int> &left,const vector<Sub>&sub){
    if(++visits>cap)return;
    while(!left.empty()&&chosen.size()+left.size()>=size_t(lim)){
        int e=left.back();left.pop_back();
        auto a=q[e];
        vector<Sub> add;
        bool can=true;
        for(auto [d,w]:sub)if(!(d&a.mask)){
            int val=(w+a.x+a.y)%3;
            if(roll(pmrem(a.mask|d),val)&4){can=false;break;}
            add.emplace_back(d|a.mask,val);
        }
        if(!can)continue;
        vector<int> next;
        for(int h:left)if(before[e][h]||before[h][e])next.push_back(h);
        if(next.size()+chosen.size()+1<size_t(lim))continue;
        // Selecting systems here in unordered order, so check all forced precedences.
        chosen.push_back(e);
        auto tmp=chosen;
        vector<int> ord;
        while(!tmp.empty()){
            bool seen=false;
            for(int i=0;i<(int)tmp.size();i++){
                bool first=true;
                for(int j:tmp)if(tmp[i]!=j&&!before[tmp[i]][j]){first=false;break;}
                if(first){
                    ord.push_back(tmp[i]);tmp.erase(tmp.begin()+i);seen=true;break;
                }
            }
            if(!seen)break;
        }
        if(tmp.empty()){
            if((int)ord.size()>=lim){
                record=ord.size();lim=record+1;
                if(show){
                    cout<<"hit "<<record<<" F="<<n/2<<" E ";
                    for(auto [i,j,c]:E)cout<<i<<","<<j<<","<<c<<" ";
                    cout<<"ports ";
                    for(int z:ord){auto h=q[z];cout<<h.a<<","<<h.b<<","<<h.x<<","<<h.y<<" ";}
                    cout<<endl;
                }
            }
            add.insert(add.end(),sub.begin(),sub.end());run(next,add);
        }
        chosen.pop_back();
        if(visits>cap)return;
    }
}
int solve(){
    for(int i=0;i<n;i++)v[i].clear();
    for(auto [a,b,c]:E){v[a].push_back({b,c});v[b].push_back({a,c});}
    fill(pm,pm+bit(n),-1);pm[0]=1;
    if(pmrem(0)!=1)return -1;
    q.clear();
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
        U d=bit(i)|bit(j);
        for(int x=0;x<3;x++)for(int y=0;y<3;y++){
            U z=roll(pmrem(d),(x+y)%3);
            if((z&2)&&!(z&4))q.push_back({i,j,x,y,d});
        }
    }
    assert(q.size()<=1024);
    vector<int> w;
    for(int i=0;i<(int)q.size();i++){
        w.push_back(i);
        for(int j=0;j<i;j++){
            before[i][j]=ok(i,j)&&good(i,j);
            before[j][i]=ok(i,j)&&good(j,i);
        }
    }
    visits=0;
    run(w,{{0,0}});allvis+=visits;
    return visits>cap?0:1;
}
int main(int argc,char **argv){
    cap=argc>1?atoi(argv[1]):3000000;
    n=12;show=true;lim=1;
    E={{3,4,0},{5,0,0},{9,6,0},{7,0,1},{2,10,0},{11,6,1},{4,9,0},{8,10,1}};
    for(int i=0;i<n;i+=2)E.push_back({i,i+1,0});
    int t=solve();
    cout<<"wire: "<<record<<" visits="<<visits<<" status="<<t<<endl;
    for(n=2;n<=4;n+=2){
        record=0;lim=1;show=false;
        int finish=0,stop=0;
        for(int g=0;g<(n==2?1:256);g++){
            E.clear();
            for(int i=0;i<n;i+=2)E.push_back({i,i+1,0});
            int at=0;
            for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(i/2!=j/2){
                int c=(g>>(2*at++))&3;
                if(c!=3)E.push_back({i,j,c});
            }
            int s=solve();
            finish+=s>0;stop+=s==0;
        }
        cout<<"F="<<n/2<<" max="<<record<<" done="<<finish<<" stop="<<stop<<endl;
    }
    if(argc<3){
        n=6;record=0;lim=1;
        vector<bool> seen(4096);
        int idx[6][6]={},cnt=0;
        for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(i/2!=j/2)idx[i][j]=idx[j][i]=cnt++;
        int nc=0,tries=0,finish=0,stop=0;
        for(int g=0;g<4096;g++)if(!seen[g]){
            ++nc;
            int s[3]={0,1,2};
            do{
                for(int signs=0;signs<8;signs++){
                    int gg=0;
                    auto act=[&](int v){return 2*s[v/2]+((v&1)^((signs>>(v/2))&1));};
                    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)
                        if(i/2!=j/2&&(g>>idx[i][j]&1))gg|=1<<idx[act(i)][act(j)];
                    seen[gg]=true;
                }
            }while(next_permutation(s,s+3));
            U possible=bit(27)-1;
            E.clear();
            for(int i=0;i<6;i+=2)E.push_back({i,i+1,0});
            vector<int> variable;
            int configs=1;
            for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(i/2!=j/2&&(g>>idx[i][j]&1)){
                U keeps=0;
                for(int a=0;a<27;a++){
                    auto lab=[&](int v){return (v%2?2:1)*(a/(v/2==0?1:v/2==1?3:9)%3);};
                    if((lab(i)+lab(j))%3==0)keeps|=bit(a);
                }
                if(!(possible&~keeps)){variable.push_back(E.size());configs*=3;}
                possible&=keeps;
                E.push_back({i,j,0});
            }
            for(int k=0;k<configs;k++){
                int w=k;
                for(int i:variable){E[i].c=w%3;w/=3;}
                ++tries;
                int res=solve();finish+=res>0;stop+=res==0;
            }
        }
        cout<<"F=3 max="<<record<<" graphs="<<nc<<" tries="<<tries<<" done="<<finish<<" stop="<<stop<<" total="<<allvis<<endl;return 0;
    }
    lim=9;record=8;show=true;
    mt19937 rng(244);
    for(n=6;n<=16;n+=2){
        int finish=0,stop=0;
        for(int g=0;g<atoi(argv[2]);g++){
            E.clear();
            for(int i=0;i<n;i+=2)E.push_back({i,i+1,0});
            for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(i/2!=j/2){
                if(g%2&&j%2)continue;
                if(rng()%n<(g%2?4u:2u))E.push_back({i,j,int(rng()%3)});
            }
            int s=solve();finish+=s>0;stop+=s==0;
        }
        cout<<"F="<<n/2<<" best="<<record<<" done="<<finish<<" stop="<<stop<<" total="<<allvis<<endl;
    }
}
