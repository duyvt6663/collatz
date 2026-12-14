#include <cstdio>
#include <cstdint>
#include <cassert>
#include <thread>
#include <atomic>
using U=uint64_t;
using Big=__uint128_t;
std::atomic<unsigned> hits{0};
void test(unsigned worker) {
  for(U residue=3+4*worker;residue<(1ULL<<23);residue+=16) {
    U x=residue, scale=1;
    unsigned i=1;
    for(; i<=23; i++){
      if(x&1){ x=3*x+1;scale*=3; }
      x/=2;
      if(scale<(1ULL<<i))break;
    }
    if(i<=23)continue;
    for(U u=residue,v=x;u<=101157272576ULL;u+=(1ULL<<23),v+=scale) {
      Big w=v;
      for(unsigned k=23; w>u; ){
        assert(k<4000 && w<(Big(1)<<122));
        if(w%2==1)w=w*3+1;
        w=w/2;
        ++k;
        if(w==139105294994ULL || w==184775702690ULL) {
          U base=w==139105294994ULL?76154559483ULL:101157272571ULL;
          std::printf("record %llu at %u\n",(unsigned long long)u,k);
          assert(k==34 && (u==base || u==base+4));
          ++hits;
        }
      }
    }
  }
}
int main() {
  std::thread a(test,0),b(test,1),c(test,2),d(test,3);
  a.join();b.join();c.join();d.join();assert(hits==4);
  std::puts("Four records verified.");
}
