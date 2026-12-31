// Vertices 0,...,3 = x0,y0,x1,y1. U = {4,5} with F=45 of weight 0.
// Edges of T not present. One optional extra physical edge per diagonal.
// Symbols 0,1,2 are weights and 3 means absent.
#include <cassert>
#include <iostream>
#include <cstdint>
using namespace std;
int addsets[8][8];
int edge(int c){return (1<<c)&7;}
int main(){
    for(int a=0;a<8;a++)for(int b=0;b<8;b++)
        for(int x=0;x<3;x++)if(a>>x&1)
            for(int y=0;y<3;y++)if(b>>y&1)addsets[a][b]|=1<<((x+y)%3);
    long long diagonal=0,legal=0,clean=0,nonempty=0,rich=0,counter=0,both=0;
    for(int g=0;g<(1<<16);g++){
        auto one=[&](int v,int j){return edge((g>>(4*v+2*j))&3);};
        auto via=[&](int v,int w){
            return addsets[one(v,0)][one(w,1)]|addsets[one(v,1)][one(w,0)];
        };
        if(via(0,3)||via(1,2))continue;
        diagonal+=256;
        for(int d=0;d<256;d++){
            int a=edge(d&3),b=edge((d>>2)&3),x=edge((d>>4)&3),y=edge(d>>6);
            int h0=a|via(0,1),h1=b|via(2,3),p=x|via(0,2),q=y|via(1,3);
            // A PM on all six uses at least one direct outside edge.
            int four=addsets[a][h1]|addsets[b][h0]|addsets[x][q]|addsets[y][p];
            if((four|h0|h1)&4)continue;
            legal++;
            bool bad=addsets[p][q]&4;
            if(bad)counter++;
            if((h0&h1&2)!=0)both++;
            if(!((h0|h1)&2)){
                ++clean;
                if(p&&q)++nonempty;
                if(p&&q&&((p&(p-1))||(q&(q-1))))++rich;
                assert(!bad);
            }else if(bad)assert(h0&h1&2);
        }
    }
    cout<<"diagonal="<<diagonal<<" legal="<<legal<<" clean="<<clean<<" nonempty="<<nonempty
        <<" rich="<<rich<<" bad_early="<<counter<<" both="<<both<<'\n';
}
