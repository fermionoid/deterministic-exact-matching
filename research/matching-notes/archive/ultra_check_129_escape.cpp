// Builds the round-128 affine trap, then traces the first strict FIFO
// success and locates a step escaping the trap's keyed linear hull.
#define main prior_experiment_main
#include "ultra_check_128_replay.cpp"
#undef main
#include <array>

int id(State e){return e.x/2*D+e.y/2;}
U reduce_key(const Quick& T,State e){
    U x=e.bits|(1U<<m);
    for(int i=T.heads[id(e)];i;i=T.rows[i].next)
        x=min(x,x^T.rows[i].mask);
    return x;
}
struct Step{State e;int up;};
struct Item{State e;int k;};
struct Trace {
    Quick T,F;
    vector<Step> story;
    int ix=-1,iy=-1;
    vector<U> vx,vy;
    vector<Step> path;
    void show(State e){
        cout<<"("<<e.x<<","<<e.y<<") mask "<<e.bits<<" cost "<<__builtin_popcount(e.bits);
    }
    void run(int mode){
        bool fifo=mode==1;
        if(mode==2){T.heads.assign(D*D,0);T.rows.resize(1);}
        Quick& basis=fifo?F:T;
        array<deque<Item>,m+1> Q;
        int active=m+1,last=-1;
        long long pop=0,seen=0;
        if(fifo)story.reserve(10000000);
        bool hit=false;
        auto offer=[&](int a,int b,U mask){
            if(a%2)swap(a,b);
            State e{a,b,mask};
            if(success(e)){
                assert(fifo);
                path.push_back({e,last});
                for(int t=last;t>=0;t=story[t].up)path.push_back(story[t]);
                reverse(path.begin(),path.end());
                cout<<"FIFO success depth "<<path.size()-1<<" popped "<<pop<<" kept "<<seen<<endl;
                hit=true;return;
            }
            if(!basis.add(id(e),mask))return;
            if(mode==2){
                if(id(e)==ix)vx.push_back(e.bits);
                if(id(e)==iy)vy.push_back(e.bits);
            }
            ++seen;
            int g=fifo?0:__builtin_popcount(mask);
            active=min(active,g);
            if(fifo)story.push_back({e,last});
            Q[g].push_back({e,fifo?int(story.size())-1:-1});
        };
        for(int i=0;i<D;++i)offer(2*i,(2*i+2*r-3)%n,0);
        while(true){
            while(active<=m&&Q[active].empty())++active;
            if(active>m)break;
            auto [e,no]=Q[active].front();Q[active].pop_front();
            ++pop;last=no;
            for(int u:{e.x,e.y}){
                int v=u==e.x?e.y:e.x;
                for(int a:{H(u),chord[u]}){
                    if(a<0)continue;
                    int b=mate(e,a);
                    U mask=e.bits;
                    auto toggle=[&](int x,int y){
                        if(chord[x]==y)mask^=1U<<index0[x];
                    };
                    if(b!=B(a)){
                        toggle(a,b);toggle(u,a);
                        offer(b,v,mask);
                    }else if(v==B(u))offer(b,a,mask);
                    else{
                        int t=B(v),w=mate(e,t);
                        toggle(t,w);toggle(u,a);
                        offer(b,w,mask);
                    }
                    if(hit)return;
                }
            }
        }
        assert(!fifo&&pop==9777282);
        cout<<"priority: "<<pop<<endl;
    }
    void analyze(){
        run(0);run(1);
        int d=-1;
        for(int k=0;k<int(path.size());++k)
            if(reduce_key(T,path[k].e)){d=k;break;}
        assert(d>0);
        State X=path[d-1].e,Y=path[d].e;
        ix=id(X);iy=id(Y);
        cout<<"first escape at depth "<<d<<": ";show(X);cout<<" -> ";show(Y);cout<<endl;
        int h=d-1;
        while(h>0&&path[h].e.bits==X.bits)--h;
        cout<<"last different active set at "<<h<<": ";show(path[h].e);cout<<endl;
        U pivot=1U<<(31-__builtin_clz(reduce_key(T,Y)));
        U f=0;
        for(int j=0;j<=m;++j){
            U z=1U<<j;
            for(int i=T.heads[iy];i;i=T.rows[i].next)z=min(z,z^T.rows[i].mask);
            if(z&pivot)f|=1U<<j;
        }
        vector<Step>().swap(story);
        run(2);
        assert(X.x==1946&&X.y==2875&&Y.x==X.x+2&&Y.y==X.y+2&&Y.bits==X.bits);
        assert(index0[X.y+1]==25&&!(X.bits>>25&1));
        int blocked=0, separated=0;
        for(U b:vx){
            bool used=b>>25&1;
            bool sep=__builtin_parity((b|(1U<<m))&f);
            assert(!sep||used);
            blocked+=used;separated+=sep;
        }
        cout<<"retained at X: blocked "<<blocked<<" nonzero separator "<<separated<<endl;
        U p[m+1]={},v[m+1]={};
        assert(vx.size()<=m+1&&vy.size()<=m+1);
        for(int i=0;i<int(vx.size());++i){
            U z=vx[i]|(1U<<m),w=1U<<i;
            assert(X.bits!=vx[i]);
            while(z){
                int k=31-__builtin_clz(z);
                if(!p[k]){p[k]=z;v[k]=w;break;}
                z^=p[k];w^=v[k];
            }
        }
        U z=X.bits|(1U<<m),comb=0;
        while(z){
            int k=31-__builtin_clz(z);assert(p[k]);
            z^=p[k];comb^=v[k];
        }
        cout<<"priority X basis "<<vx.size()<<" expression";
        for(int i=0;i<int(vx.size());++i)if(comb>>i&1)cout<<" "<<vx[i];
        cout<<endl<<"priority Y basis "<<vy.size()<<" test "<<f<<":";
        for(U t:vy){
            cout<<" "<<t;
            assert(!__builtin_parity((t|(1U<<m))&f));
        }
        assert(__builtin_parity((Y.bits|(1U<<m))&f));
        cout<<endl;
    }
};
int main(){init();Trace t;t.analyze();}

