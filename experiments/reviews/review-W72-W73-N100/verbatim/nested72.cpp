#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
using U=__uint128_t;
constexpr int depth=38;
struct Bin { uint64_t count=0; U least=0; };
std::map<unsigned,Bin> hist[depth+1][2];
U powers[depth+1];
std::string decimal(U v){
    return v<10 ? std::to_string(unsigned(v)) : decimal(v/10)+char('0'+v%10);
}
void visit(int d,int last,U start,U end){
    if(d>=2 && start>=2){
        unsigned key=1;
        U x=end;
        int prev=last;
        while(true){
            int e=int(x&7);
            if(e+prev>1) break;
            assert(key<(1u<<30) && x<=~U(0)-(x>>3));
            key=2*key+e;
            x+=x>>3;
            prev=e;
        }
        auto &bin=hist[d][last][key];
        if(!bin.count || start<bin.least) bin.least=start;
        ++bin.count;
    }
    if(d==depth) return;
    for(int e=0; e+last<=1; ++e){
        unsigned digit=(e+8-unsigned(end&7))&7;
        U x=end+powers[d]*digit;
        visit(d+1,e,start+(U(digit)<<(3*d)),x+(x>>3));
    }
}
int main(){
    powers[0]=1;
    for(int i=1;i<=depth;++i) powers[i]=9*powers[i-1];
    visit(0,0,0,0);
    for(int d=2;d<=depth;++d)
        for(int b=0;b<2;++b)
            for(auto [key,bin]:hist[d][b])
                std::cout<<d<<' '<<b<<' '<<key<<' '<<bin.count<<' '<<decimal(bin.least)<<'\n';
}
