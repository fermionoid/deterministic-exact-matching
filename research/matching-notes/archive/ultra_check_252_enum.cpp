#define FAMILY_ONLY
#include "ultra_check_252_find.cpp"
long long allw=0,feas=0,mintrap=0,physicaltrap=0,actual=0,actualtrap=0;
int pos[64],mate[64];
U ids[64];
string word;
void examine(){
    allw++;
    vector<U> x;
    bool sol=false;
    for(U p:paths){
        U h=0;
        for(;p;p&=p-1)h|=ids[__builtin_ctzll(p)];
        U o=(h^(h>>1))&low;
        if(!o)sol=true;
        if(pc(o)<=4)x.push_back(h);
    }
    if(!sol)return;
    feas++;
    Family a(x,false),b(x,true);
    bool trap=a.solve();
    mintrap+=trap;
    if(b.solve()){
        if(!physicaltrap)b.out(word,true);
        physicaltrap++;
    }
    int left=d;U start=0,used=0;
    for(int j=0;j<2*m&&left;j++)if(!(used>>j&1)){
        for(int i=j;left&&!(used>>i&1);i=mate[i^1]){
            used|=U(3)<<(i&~1);
            start|=ids[i]|ids[i^1];left--;
        }
    }
    U odd=((start^(start>>1))&low)*3;
    if(a.fails((start&~odd)|(odd&low))){
        if(!actual)cout<<"first canonical failure "<<word<<" trap "<<trap<<endl;
        actual++;
        actualtrap+=trap;
    }
}
void go(int i,int next,int opened){
    if(i==2*m){examine();return;}
    if(next<m){
        word.push_back('a'+next);ids[i]=U(1)<<(2*next);
        pos[next]=i;
        go(i+1,next+1,opened|(1<<next));
        word.pop_back();
    }
    for(int u=opened;u;u&=u-1){
        int k=__builtin_ctz(u);
        word.push_back('a'+k);ids[i]=U(2)<<(2*k);
        mate[i]=pos[k];mate[pos[k]]=i;
        go(i+1,next,opened^(1<<k));
        word.pop_back();
    }
}
int main(int argc,char**argv){
    m=atoi(argv[1]);d=atoi(argv[2]);assert(m<=20&&d>=1&&d<m);
    gen(0,d,0);go(0,0,0);
    cout<<m<<" "<<d<<" words "<<allw<<" solvable "<<feas<<" weak "<<mintrap
        <<" physical "<<physicaltrap<<" BFSfail "<<actual<<" BFStrap "<<actualtrap<<endl;
}
