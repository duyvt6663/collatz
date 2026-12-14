#include <cstdint>
#include <algorithm>
#include <vector>
#include <iostream>
using U=__uint128_t;
using S=uint64_t;
void print(U x){if(x>=10)print(x/10); std::cout<<int(x%10);}
int main(){
  constexpr int m=42,h=21; const U mask=(U(1)<<(3*m))-1;
  U t=1; for(int i=0;i<8;i++) t*=2-9*t;
  U weights[m];U u=-t;
  for(int i=0;i<m;i++,u=u*8*t)weights[i]=u&mask;
  std::vector<S> b(1<<h,0);
  for(int i=0;i<h;i++)for(int j=0;j<1<<i;j++)b[j+(1<<i)]=(b[j]+S(weights[i+h]>>63))&((S(1)<<63)-1);
  std::sort(b.begin(),b.end()); U best=U(b[1])<<63,a=0;
  for(int j=0;j<1<<h;j++){
    if(j){auto w=__builtin_ctz(j); if((j^(j>>1))&(1<<w))a=(a+weights[w])&mask;else a=(a-weights[w])&mask;}
    auto p=std::upper_bound(b.begin(),b.end(),S((mask-a)>>63));
    U c=(a+(U(p==b.end()?b.front():*p)<<63))&mask;
    if(c<best&&c)best=c;
  }
  print(best);std::cout<<"\n";
  for(U x=best;;){
    unsigned d=unsigned(-x&7);
    std::cout<<d; if(d>=2)break;
    x=(x*9+d)/8;
  }std::cout<<"\n";
}
