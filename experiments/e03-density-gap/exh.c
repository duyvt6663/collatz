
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
#define HB 200
#define HW 0.5
#define HLO (-50.0)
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

#define TB (1u<<24)
static uint16_t *tab;
static void build(void){
  tab=malloc(TB*2); tab[0]=0; tab[1]=0;
  for(uint64_t n=2;n<TB;n++){ uint64_t x=n,s=0;
    while(x>=n){ if(x&1){x=3*x+1;s++;} else {int t=__builtin_ctzll(x); x>>=t; s+=t;} }
    tab[n]=s+tab[x]; }
}
static inline uint64_t steps_fast(uint64_t n,int*fb){
  if(n<TB) return tab[n];
  uint64_t x=n,s=0;
  while(x>=TB){
    if(x&1){ if(x>(UINT64_MAX-1)/3){ if(fb)*fb=1; return s+steps_plain(x,0);} x=3*x+1; s++; }
    int t=__builtin_ctzll(x); x>>=t; s+=t;
  }
  return s+tab[x];
}
typedef struct { uint64_t cnt[2][6]; uint64_t tot[2]; double sd[2],sd2[2],sz[2],sz2[2],ss[2]; uint64_t hist[HB+2]; uint64_t fb; uint64_t maxs; } acc_t;
static uint64_t N, nextchunk, nchunks; static const uint64_t CH=1<<20; static int nthreads;
static pthread_mutex_t mu=PTHREAD_MUTEX_INITIALIZER; static acc_t total;
static void* work(void*arg){
  acc_t a; memset(&a,0,sizeof a);
  for(;;){
    pthread_mutex_lock(&mu); uint64_t c=nextchunk++; pthread_mutex_unlock(&mu);
    if(c>=nchunks) break;
    uint64_t lo=c*CH*2+1, hi=lo+CH*2; if(hi>N) hi=N; /* odd n in [lo,hi) */
    for(uint64_t n=lo;n<hi;n+=2){
      int fb=0; uint64_t s=steps_fast(n,&fb); a.fb+=fb; if(s>a.maxs)a.maxs=s;
      double L=log((double)n);
      int inb=(3*n>N);
      for(int r=0;r<2;r++){
        if(r==1&&!inb) break;
        a.tot[r]++;
        for(int k=0;k<6;k++) if((double)s<=floor(CS[k]*L)) a.cnt[r][k]++;
        double d=(double)s-A_MEAN*L; a.sd[r]+=d; a.sd2[r]+=d*d; a.ss[r]+=s;
        if(L>0){ double z=d/sqrt(L); a.sz[r]+=z; a.sz2[r]+=z*z;
          if(r==1){ int b=(int)floor((z-HLO)/HW); if(b<0)b=0; if(b>=HB)b=HB; a.hist[b]++; } }
      }
    }
  }
  pthread_mutex_lock(&mu);
  for(int r=0;r<2;r++){ total.tot[r]+=a.tot[r]; for(int k=0;k<6;k++) total.cnt[r][k]+=a.cnt[r][k];
    total.sd[r]+=a.sd[r]; total.sd2[r]+=a.sd2[r]; total.sz[r]+=a.sz[r]; total.sz2[r]+=a.sz2[r]; total.ss[r]+=a.ss[r]; }
  for(int i=0;i<HB+2;i++) total.hist[i]+=a.hist[i]; total.fb+=a.fb; if(a.maxs>total.maxs) total.maxs=a.maxs;
  pthread_mutex_unlock(&mu); return 0;
}
int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage: exh threads k1 k2 ...  (N=2^k; prints CSV rows)\n");return 1;}
  nthreads=atoi(argv[1]); if(nthreads>10) nthreads=10;
  /* validation */
  int fb=0; if(steps_plain(27,&fb)!=111||steps_plain(8400511,&fb)!=685){fprintf(stderr,"VALIDATION FAIL\n");return 2;}
  fprintf(stderr,"validated: 27->111, 8400511->685\n");
  build();
  /* table vs plain cross-check */
  for(uint64_t n=1;n<1000000;n+=2) if(steps_plain(n,0)!=tab[n]){fprintf(stderr,"TABLE MISMATCH %llu\n",(unsigned long long)n);return 3;}
  uint64_t x=88172645463325252ULL; for(int i=0;i<200000;i++){x^=x<<13;x^=x>>7;x^=x<<17; uint64_t n=(x>>20)|1; if(steps_fast(n,0)!=steps_plain(n,0)){fprintf(stderr,"FAST MISMATCH %llu\n",(unsigned long long)n);return 3;}}
  fprintf(stderr,"table/fast cross-checks ok\n");
  printf("k,range,c,total,count,fraction\n");
  FILE*hf=fopen("exh_hist.csv","a");
  for(int ai=2;ai<argc;ai++){
    int k=atoi(argv[ai]); N=1ULL<<k; nextchunk=0; nchunks=(N/2+CH-1)/CH; memset(&total,0,sizeof total);
    pthread_t th[10]; for(int i=0;i<nthreads;i++) pthread_create(&th[i],0,work,0); for(int i=0;i<nthreads;i++) pthread_join(th[i],0);
    for(int r=0;r<2;r++) for(int c=0;c<6;c++)
      printf("%d,%s,%s,%llu,%llu,%.9f\n",k,r?"b_N/3_to_N":"a_1_to_N",CN[c],(unsigned long long)total.tot[r],(unsigned long long)total.cnt[r][c],(double)total.cnt[r][c]/total.tot[r]);
    for(int r=0;r<2;r++){ double n=total.tot[r]; double m=total.sz[r]/n; printf("%d,%s,stats,%llu,mean_steps=%.6f,meanZ=%.6f sdZ=%.6f mean(steps-10.428lnn)=%.6f\n",k,r?"b_N/3_to_N":"a_1_to_N",(unsigned long long)total.tot[r],total.ss[r]/n,m,sqrt(total.sz2[r]/n-m*m),total.sd[r]/n); }
    for(int i=0;i<=HB;i++) fprintf(hf,"%d,%.2f,%llu\n",k,HLO+i*HW,(unsigned long long)total.hist[i]);
    fprintf(stderr,"k=%d done, 128bit-fallbacks=%llu max_steps=%llu\n",k,(unsigned long long)total.fb,(unsigned long long)total.maxs);
    fflush(stdout); fflush(hf);
  }
  return 0;
}
