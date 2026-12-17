// C++17. Use ordered bits per letter = first and second occurrence.
// In record mode, normalize "only second covered" into "only first".
#include <vector>
#include <algorithm>
#include <unordered_map>
#include <cassert>
#include <iostream>
#include <random>
#include <string>
using namespace std;
using U=uint64_t;
const U low=0x5555555555555555ull;
int pc(U x){return __builtin_popcountll(x);}
int m,d;
vector<U> paths;
void gen(int p,int left,U mask){
    if(!left){paths.push_back(mask);return;}
    for(int i=p;i<=2*m-2*left;i++)gen(i+2,left-1,mask|(U(3)<<i));
}
struct Family{
    vector<U> states;
    vector<int> ids;
    vector<U> keys;
    vector<vector<int>> seq;
    vector<int> good;
    vector<int> chosen;
    int k2=0,nt=0;
    Family(const vector<U>&physical,bool detail){
        unordered_map<U,int> index;
        index[0]=0;keys.push_back(0);seq.emplace_back();
        for(auto t:physical){
            U mask=((t^(t>>1))&low)*3;
            U z=detail?t:t&~mask|(mask&low);
            U k=z&mask;
            if(!index.count(k)){
                index[k]=keys.size();keys.push_back(k);seq.emplace_back();
                if(pc(k)==2)k2++;
            }
            int id=index[k];
            seq[id].push_back(states.size());states.push_back(z);ids.push_back(id);
        }
        nt=seq[0].size();
    }
    bool solve(){
        if(nt==0||k2==0)return false;
        good.assign(seq.size(),1);
        chosen.assign(seq.size(),0);
        good[0]=0;
        vector<U>bad;
        for(int j:seq[0])bad.push_back(states[j]);
        vector<int>already(seq.size());
        bool change=true;
        while(change){
            change=false;
            for(int i=1;i<(int)seq.size();i++) if(good[i]){
                auto &v=seq[i];int &pos=chosen[i];
                while(pos<(int)v.size()){
                    U x=states[v[pos]];bool works=true;
                    for(int h=already[i];h<(int)bad.size();h++)if(pc(bad[h]^x)<=4){works=false;break;}
                    if(works)break;
                    ++pos;already[i]=0;
                }
                already[i]=bad.size();
                if(pos==(int)v.size()){
                    if(pc(keys[i])==2)return false;
                    good[i]=0;change=true;
                    for(int j:v)bad.push_back(states[j]);
                }
            }
        }
        return true;
    }
    bool fails(U start){
        int source=-1;
        vector<int> ordered;
        for(int j=0;j<(int)states.size();j++){
            if(states[j]==start)source=j;
            ordered.push_back(j);
        }
        assert(source>=0);
        if(!ids[source])return false;
        auto cmp=[&](int a,int b){U delta=states[a]^states[b];return delta&&((states[b]>>__builtin_ctzll(delta))&1);};
        sort(ordered.begin(),ordered.end(),cmp);
        vector<int> pending{source};
        vector<char> used(keys.size());
        used[ids[source]]=1;
        for(int k=0;k<(int)pending.size();k++){
            U x=states[pending[k]];
            for(int j:seq[0])if(pc(states[j]^x)<=4)return false;
            for(int j:ordered)if(!used[ids[j]]&&pc(states[j]^x)<=4){
                used[ids[j]]=1;pending.push_back(j);
            }
        }
        return true;
    }
    void out(const string&w,bool detail){
        int n=0;for(int i:good)n+=i;
        cout<<m<<" "<<d<<" "<<w<<" detail "<<detail<<" target "<<nt<<" k2 "<<k2<<" keys "<<keys.size()-1<<" kept "<<n<<"\n"<<flush;
    }
};
long long tested=0,feasible=0,weak=0,strong=0;
mt19937 rnd(252);
#ifndef FAMILY_ONLY
int main(int argc,char**argv){
    m=atoi(argv[1]);d=atoi(argv[2]);int trials=atoi(argv[3]);int type=argc>=5?atoi(argv[4]):0;
    gen(0,d,0);
    vector<int> z;
    for(int i=0;i<m;i++)z.push_back(i),z.push_back(i);
    for(int rep=0;rep<trials;rep++){
        if(type==4||type==5||type==6){
            vector<int> v(m);for(int i=0;i<m;i++)v[i]=i;shuffle(v.begin(),v.end(),rnd);
            for(int i=0;i<m;i++){z[2*i]=i;z[2*i+1]=v[i];}
        }else shuffle(z.begin(),z.end(),rnd);
        if(type==10||type==11){
            string fixed; if(!(cin>>fixed))break;
            assert(fixed.size()==2*m);
            for(int i=0;i<2*m;i++)z[i]=fixed[i]-'a';
        }
        int map[64];int cnt=0;string w;
        fill_n(map,64,-1);U bit[64]={};int dup[64]={};
        bool skip=false;
        for(int i=0;i<2*m;i++){
            if((type==1||type==5)&&i&&z[i-1]==z[i])skip=true;
            if(map[z[i]]<0)map[z[i]]=cnt++;
            int a=map[z[i]];
            w+=char('a'+a);bit[i]=U(1)<<(2*a+dup[a]++);
        }
        if(skip)continue;
        tested++;
        vector<U>physical;int targets=0;
        for(auto p:paths){
            U x=0;for(U v=p;v;v&=v-1)x|=bit[__builtin_ctzll(v)];
            U k=(x^(x>>1))&low;
            if(!k)targets++;
            if(pc(k)<=4)physical.push_back(x);
        }
        if(!targets)continue;
        feasible++;
        if(type==10){
             Family g(physical,true);
             bool ok2=g.solve();
             if(ok2){g.out(w,true);strong++;break;}
             continue;
        }
        Family f(physical,false);
        bool ok=f.solve();
        if(type==8||type==9){
            int mate[64];
            for(int a=0;a<2*m;a++)for(int b=0;b<2*m;b++)if(a!=b&&w[a]==w[b])mate[a]=b;
            int take=d,tours=0;
            U starter=0;
            vector<char> done(2*m);
            for(int a=0;a<2*m;a++)if(!done[a]){
                ++tours;
                for(int i=a;!done[i];i=mate[i^1]){
                    done[i]=done[i^1]=1;
                    if(take>0){starter|=bit[i]|bit[i^1];--take;}
                }
            }
            if(tours!=1)continue;
            U odd=((starter^(starter>>1))&low)*3;
            U record=(starter&~odd)|(odd&low);
            if(type==8&&f.fails(record)){
                cout<<"canonical record failure trap "<<ok<<" ";f.out(w,false);break;
            }
            if(type==9){
                Family g(physical,true);
                if(g.fails(starter)){cout<<"canonical physical failure ";g.out(w,true);break;}
            }
            continue;
        }
        if(ok&&(weak++==0||type==7))f.out(w,false);
        if((ok||type>=2)&&strong==0){
            Family g(physical,true);
            if(g.solve()){
                g.out(w,true);strong++;break;
            }
        }
        if(type==3&&ok)break;
    }
    cerr<<"m "<<m<<" d "<<d<<" input "<<tested<<" feasible "<<feasible<<" weak "<<weak<<" strong "<<strong<<"\n";
}

#endif
