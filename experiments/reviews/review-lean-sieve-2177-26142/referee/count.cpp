// Referee forward count for one cell of the 41-transition sieve (independent of
// sieve.py and of the Lean packed evaluation). Plain arrays indexed by
// (height, mark, accumulated fee); prints hist[c] = sum over surviving words of
// cap(final height), for every accumulated fee c < TOP.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
typedef unsigned __int128 u128;
static u128 parse(const char* s){ u128 v=0; for(;*s;++s){ if(*s<'0'||*s>'9') break; v=v*10+(*s-'0'); } return v; }
static std::string str(u128 v){ if(!v) return "0"; std::string s; while(v){ s.insert(s.begin(), char('0'+int(v%10))); v/=10; } return s; }
static void die(const char* m){ fprintf(stderr,"FAIL %s\n",m); exit(1); }
int main(int argc,char**argv){
  FILE* f=fopen(argv[1],"r"); if(!f) die("open");
  char row[4]; int k; unsigned long long z,w; int tip,top,cut,N,HMAX;
  if(fscanf(f,"%3s %d %llu %llu %d %d %d %d %d",row,&k,&z,&w,&tip,&top,&cut,&N,&HMAX)!=9) die("hdr");
  int sieve = argc>2 ? atoi(argv[2]) : 1;
  std::vector<long long> phi(HMAX+1); for(int i=0;i<=HMAX;i++) if(fscanf(f,"%lld",&phi[i])!=1) die("phi");
  std::vector<u128> cap(HMAX+1); char buf[128];
  for(int i=0;i<=HMAX;i++){ if(fscanf(f,"%127s",buf)!=1) die("cap"); cap[i]=parse(buf); }
  std::vector<int> inc(N); std::vector<std::vector<long long>> price(N, std::vector<long long>(HMAX+1));
  for(int j=0;j<N;j++){ if(fscanf(f,"%d",&inc[j])!=1) die("inc"); for(int i=0;i<=HMAX;i++) if(fscanf(f,"%lld",&price[j][i])!=1) die("price"); }
  fclose(f);
  const int H1=HMAX+1; auto at=[&](int h,int m,int c){ return ((size_t)h*2+m)*top+c; };
  std::vector<u128> cur((size_t)H1*2*top,0), nxt((size_t)H1*2*top,0);
  for(int h=0;h<cut;h++) cur[at(h,0,0)]=1;
  int maxh=cut-1;
  for(int j=0;j<N;j++){
    std::fill(nxt.begin(),nxt.end(),(u128)0);
    int newmax=0;
    for(int h=0;h<=maxh;h++) for(int m=0;m<2;m++){
      // nonzero range of this source
      int lo=-1,hi=-1; for(int c=0;c<top;c++) if(cur[at(h,m,c)]){ if(lo<0) lo=c; hi=c; }
      if(lo<0) continue;
      int n=h+inc[j];                       // number of successor heights: H in [0,n), exponent a=n-H>=1
      for(int H=0;H<n;H++){
        int a=n-H;
        if(sieve && (m||h<=1) && a>=3) continue;           // merge with a verified predecessor
        int m2 = (sieve && (m||h==0) && a==1) ? 1 : 0;     // floor(x/2) known to reach one
        long long extra=0; bool bonus=(h>0 && H==0);
        if(j==0 && bonus) extra+=tip;
        if(j==N-1) extra+= tip - (bonus?tip:0);
        if(phi[H] > price[j][H]+phi[h]) die("negative fee");
        long long fee=price[j][H]+phi[h]-phi[H]+extra;
        if(H>newmax) newmax=H;
        for(int c=lo;c<=hi && c+fee<top;c++){ u128 v=cur[at(h,m,c)]; if(v){ u128& d=nxt[at(H,m2,c+fee)]; u128 s=d+v; if(s<d) die("ovf"); d=s; } }
      }
    }
    std::swap(cur,nxt); maxh=newmax; if(maxh>HMAX) die("hmax");
  }
  std::vector<u128> hist(top,0);
  for(int H=0;H<=maxh;H++) for(int m=0;m<2;m++) for(int c=0;c<top;c++){
    u128 v=cur[at(H,m,c)]; if(!v) continue;
    if(cap[H] && v > ((u128)-1)/cap[H]) die("mul ovf");
    u128 s=hist[c]+v*cap[H]; if(s<hist[c]) die("add ovf"); hist[c]=s; }
  printf("%s %d %llu %llu",row,k,z,w); for(int c=0;c<top;c++) printf(" %s",str(hist[c]).c_str()); printf("\n");
  return 0;
}
