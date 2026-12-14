#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
constexpr int cap=1024;
int H[cap+1];

int loss(uint64_t v){
    int a=0;
    for(int i=1;i<=cap;i++){
        if(v&1){
            if(v>(UINT64_MAX-1)/3) throw std::overflow_error("3v+1");
            v=3*v+1;
            ++a;
        }
        v/=2;
        if(i>H[a]) return i;
    }
    throw std::runtime_error("horizon exhausted");
}

int main(int argc,char**argv){
    if(argc!=2) return 1;
    const auto stop=std::stoull(argv[1]);
    if(stop==UINT64_MAX || stop<1) return 1;
    for(auto& h:H) if(!(std::cin>>h)) return 1;
    uint64_t x=1,runner=0,ties=1;
    int t=loss(x),second=0;
    for(uint64_t y=2;y<=stop;y++){
        int d=loss(y);
        if(d>t){
            std::cout<<x<<" "<<y<<" "<<t<<" "<<second<<" "<<runner<<" "<<ties<<"\n";
            second=t;
            runner=x;
            x=y;
            t=d;
            ties=1;
        }else{
            if(d>second){second=d;runner=y;}
            if(d==t) ++ties;
        }
    }
    std::cerr<<"At bound "<<stop<<" last record "<<x<<" loses at "<<t<<"\n";
}
