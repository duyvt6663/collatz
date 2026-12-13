
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
typedef unsigned __int128 u128;
static const double CS[6]={10.46,10.42818,11,12,15,20};
static const char* CN[6]={"10.46","10.42818","11","12","15","20"};
#define A_MEAN 10.428
#define HB 400
#define HW 0.5
#define HLO (-100.0)
/* 256-bit fallback (4 limbs) for orbit values beyond 2^126 */
typedef struct {uint64_t l[4];} u256;
static int ov256=0;
static uint64_t steps256_from(u128 x){
  u256 v; v.l[0]=(uint64_t)x; v.l[1]=(uint64_t)(x>>64); v.l[2]=v.l[3]=0;
  uint64_t s=0;
  for(;;){
    if(v.l[3]==0&&v.l[2]==0&&v.l[1]==0&&v.l[0]==1) return s;
    if(v.l[0]&1){ /* 3v+1 */
      u128 c=1; for(int i=0;i<4;i++){u128 t=(u128)v.l[i]*3+c; v.l[i]=(uint64_t)t; c=t>>64;}
      if(c){fprintf(stderr,"u256 overflow\n"); abort();}
      s++;
    } else {
      for(int i=0;i<3;i++) v.l[i]=(v.l[i]>>1)|(v.l[i+1]<<63);
      v.l[3]>>=1; s++;
    }
  }
}
/* plain ordinary-step count, 128-bit with guard; falls back to 256-bit. *fb set if fallback used */
static uint64_t steps_plain(u128 n,int*fb){
  u128 x=n; uint64_t s=0; const u128 LIM=(~(u128)0-1)/3;
  while(x!=1){
    if(x&1){ if(x>LIM){ if(fb)*fb=1; return s+steps256_from(x);} x=3*x+1; s++; }
    else { uint64_t lo=(uint64_t)x; int t= lo? __builtin_ctzll(lo): 64+__builtin_ctzll((uint64_t)(x>>64)); x>>=t; s+=t; }
  }
  return s;
}

static uint64_t S; static int nthreads; static u128 Nn;
typedef struct { int id; uint64_t cnt[6]; uint64_t hist[HB+2]; double sz,sz2,ss,sd; uint64_t fb,n; uint64_t samples; } th_t;
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
typedef struct {uint64_t s[4];} rng_t;
static uint64_t splitmix(uint64_t*x){uint64_t z=(*x+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
static uint64_t nxt(rng_t*r){uint64_t*s=r->s;uint64_t res=rotl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return res;}
static void* work(void*arg){
  th_t*t=arg; rng_t r; uint64_t sd=0xC0117A72ULL*(t->id+1)^(uint64_t)(Nn>>1)*31+(uint64_t)(Nn>>64); for(int i=0;i<4;i++) r.s[i]=splitmix(&sd);
  u128 lo=Nn/3+1, hi=Nn-1, rng=hi-lo+1; /* n in [lo,hi], 3n>N, n<N */
  for(uint64_t i=0;i<t->samples;i++){
    u128 n; do{ u128 v=((u128)nxt(&r)<<64)|nxt(&r); n=lo+v%rng; }while(!(n&1));
    int fb=0; uint64_t s=steps_plain(n,&fb); t->fb+=fb;
    double L=log((double)n);
    for(int k=0;k<6;k++) if((double)s<=floor(CS[k]*L)) t->cnt[k]++;
    double d=(double)s-A_MEAN*L, z=d/sqrt(L); t->sz+=z; t->sz2+=z*z; t->ss+=s; t->sd+=d;
    int b=(int)floor((z-HLO)/HW); if(b<0)b=0; if(b>=HB)b=HB; t->hist[b]++; t->n++;
  }
  return 0;
}
int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage: mc threads samples k1 k2 ...\n");return 1;}
  nthreads=atoi(argv[1]); if(nthreads>10)nthreads=10; uint64_t total=strtoull(argv[2],0,10);
  int fb=0; if(steps_plain(27,&fb)!=111||steps_plain(8400511,&fb)!=685){fprintf(stderr,"VALIDATION FAIL\n");return 2;}
  /* 256-bit path self-test: orbit of 2^130+1 via fallback vs forced */
  { u128 big=((u128)1<<127)+1; int f=0; uint64_t a=steps_plain(big,&f); uint64_t b=steps256_from(big); if(a!=b||!f){fprintf(stderr,"256 FALLBACK TEST FAIL\n");return 3;} }
  fprintf(stderr,"validated: 27->111, 8400511->685, 256-bit fallback consistent\n");
  printf("k,range,c,total,count,fraction,ci95_lo,ci95_hi\n");
  FILE*hf=fopen("mc_hist.csv","a"); FILE*st=fopen("mc_stats.csv","a");
  for(int ai=3;ai<argc;ai++){
    int k=atoi(argv[ai]); Nn=(u128)1<<k;
    th_t th[10]; pthread_t pt[10]; memset(th,0,sizeof th);
    for(int i=0;i<nthreads;i++){th[i].id=i; th[i].samples=total/nthreads+(i<(int)(total%nthreads));pthread_create(&pt[i],0,work,&th[i]);}
    uint64_t cnt[6]={0},hist[HB+2]={0},fbs=0,n=0; double sz=0,sz2=0,ss=0,sd=0;
    for(int i=0;i<nthreads;i++){pthread_join(pt[i],0); for(int c=0;c<6;c++)cnt[c]+=th[i].cnt[c]; for(int b=0;b<HB+2;b++)hist[b]+=th[i].hist[b]; sz+=th[i].sz;sz2+=th[i].sz2;ss+=th[i].ss;sd+=th[i].sd;fbs+=th[i].fb;n+=th[i].n;}
    for(int c=0;c<6;c++){ double p=(double)cnt[c]/n, z=1.959964, den=1+z*z/n, ce=(p+z*z/(2*n))/den, hw=z*sqrt(p*(1-p)/n+z*z/(4.0*n*n))/den;
      printf("%d,b_N/3_to_N_MC,%s,%llu,%llu,%.9f,%.9f,%.9f\n",k,CN[c],(unsigned long long)n,(unsigned long long)cnt[c],p,ce-hw,ce+hw);}
    double m=sz/n; fprintf(st,"%d,%llu,%.6f,%.6f,%.6f,%.6f,%llu\n",k,(unsigned long long)n,ss/n,sd/n,m,sqrt(sz2/n-m*m),(unsigned long long)fbs);
    for(int b=0;b<=HB;b++) fprintf(hf,"%d,%.2f,%llu\n",k,HLO+b*HW,(unsigned long long)hist[b]);
    fprintf(stderr,"k=%d done, n=%llu, 256-bit fallbacks=%llu\n",k,(unsigned long long)n,(unsigned long long)fbs);
    fflush(stdout);fflush(hf);fflush(st);
  }
  return 0;
}
