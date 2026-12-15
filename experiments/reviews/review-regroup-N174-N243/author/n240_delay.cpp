#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <thread>
using W=uint64_t;
constexpr W limit=7216102492ULL;
constexpr int step=12;
constexpr W size=W(1)<<step;
constexpr int workers=5;
struct Transition {W m,c;};
std::array<Transition,size> block;
struct Result { W checked=0, witness=0; int maxsteps=0; };
std::array<Result,workers> results;
void run(int id){
    Result out;
    for(W r=id;r<size;r+=workers){
        W first=(r<3?r+size:r);
        W M=block[r].m, C=block[r].c;
        // A contracting block that already descends at the first representative
        // descends for all later representatives in this residue.
        if(M<size && (first>>step)*M+C<first)continue;
        for(W x=first;x<=limit;x+=size){
            W y=x;
            int j=0;
            do{
                auto b=block[y&(size-1)];
                __uint128_t next=__uint128_t(y>>step)*b.m+b.c;
                assert(next<=UINT64_MAX);
                y=W(next); j+=step;
                if(j>3000){std::cerr<<"long "<<x<<std::endl;std::abort();}
            }while(y>=x);
            ++out.checked;
            if(j>out.maxsteps){out.maxsteps=j;out.witness=x;}
        }
    }
    results[id]=out;
}
int main(){
    for(W r=0;r<size;++r){
        W y=r,m=1;
        for(int i=0;i<step;++i){
            if(y%2){y=(3*y+1)/2;m*=3;}
            else y/=2;
        }
        block[r]={m,y};
    }
    std::array<std::thread,workers> pool;
    for(int i=0;i<workers;++i)pool[i]=std::thread(run,i);
    for(auto& t:pool)t.join();
    for(auto row:results)std::cout<<row.checked<<" "<<row.maxsteps<<" "<<row.witness<<std::endl;
}
